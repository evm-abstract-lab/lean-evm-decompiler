import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { once } from "node:events";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

const root = fileURLToPath(new URL("../../", import.meta.url));
const weth = "0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2";
const router = "0x7a250d5630b4cf539739df2c5dacb4c659f2488d";
const indirect = "0x" + "11".repeat(20);
const joined = "0x" + "22".repeat(20);
const dynamicBytes = "0x" + "33".repeat(20);
const multilineInputs = "0x" + "44".repeat(20);
const dynamicCode = "36805f6080376080f3";
const joinedCode = "36600c5760606040526013565b5f5f356040525b60405100";
const header = "0x" + "b5".repeat(32);
const fixture = "Tests/Fixtures/weth9.hex";

function checkReadingWidth(text, view) {
  let blockComment = false;
  for (const [index, line] of text.split("\n").entries()) {
    // Literal data and comments are intentionally atomic. An unbroken string
    // or hex literal can also exceed the target width without being split.
    if (blockComment) {
      const end = line.indexOf("*/");
      blockComment = end < 0;
      if (blockComment || line.slice(end + 2).trim() === "") continue;
    } else if (line.trimStart().startsWith("/*")) {
      const end = line.indexOf("*/");
      blockComment = end < 0;
      if (blockComment || line.slice(end + 2).trim() === "") continue;
    }
    if (/^\s*(?:\/\/|data \[|metadata \[)/.test(line)) continue;
    const literals = line.match(/"(?:\\.|[^"\\])*"|0x[\da-f]+/gi) || [];
    if (literals.some(literal => [...literal].length > 160)) continue;
    assert.ok([...line].length <= 160,
      `${view} ordinary code exceeds 160 columns at line ${index + 1}: ${line}`);
  }
}

async function checkByteLocalHelp(page) {
  for (const [role, description] of [
    ["byteScalar", /共享的标量表达式/],
    ["bytePart", /字节片段.*对应路径/],
    ["byteIndex", /局部字节索引.*yield/],
    ["byteAddress", /自然数地址.*不会读取内存/],
    ["byteOffset", /自然数偏移.*捕获的字节值/],
    ["byteChoice", /字节查询的结果.*yield/],
    ["byteSource", /来源索引.*none/]
  ]) {
    // Rows exist before their offscreen tokens are highlighted. Scroll the
    // raw-text row first, then wait for its interactive register token.
    const row = page.locator(".line").filter({hasText: new RegExp(`\\b${role}\\d+_\\d+\\b`)}).first();
    await row.scrollIntoViewIfNeeded();
    const symbol = row.locator(".reg").filter({hasText: new RegExp(`^${role}\\d+_\\d+$`)}).first();
    await symbol.click();
    assert.match(await page.locator("#symbol-help").textContent(), description,
      `${role} is missing its byte-value explanation`);
  }
}

async function checkGeneratorFolding(page, text) {
  const lines = text.split("\n");
  const start = lines.findIndex(line => /^\s*bytePart\d+_\d+ = bytes_generate\(0x20, byteIndex\d+_\d+ => \{$/.test(line));
  assert.ok(start >= 0, "the fixed-width byte query must have a visible generator body");
  const indent = lines[start].length - lines[start].trimStart().length;
  const end = lines.findIndex((line, index) => index > start && line.trim() === "})" &&
    line.length - line.trimStart().length === indent);
  assert.ok(end > start + 1, "generator is missing its matching }) at the original indentation");
  const yielded = lines.findIndex((line, index) => index > start && index < end && /^\s*yield byteChoice\d+_\d+$/.test(line));
  assert.ok(yielded > start, "generator must yield its selected byte");
  const row = index => page.locator(`.line[data-n="${index + 1}"]`);
  const heading = row(start);
  const closing = row(end);
  const following = row(end + 1);
  await heading.scrollIntoViewIfNeeded();
  assert.ok(await row(yielded).isVisible());
  assert.ok(await closing.isVisible());
  assert.ok(await following.isVisible());
  await heading.getByRole("button").click();
  assert.equal(await heading.getByRole("button").getAttribute("aria-expanded"), "false");
  assert.ok(await row(yielded).isHidden());
  assert.ok(await closing.isHidden(), "folded byte generator left its closing }) visible");
  assert.ok(await following.isVisible(), "folding a byte generator hid the following assignment");
  await heading.getByRole("button").click();
  assert.ok(await row(yielded).isVisible());
  assert.ok(await closing.isVisible());
}

async function checkFolding(page, fullText) {
  const rowWith = (text) => page.locator(".line").filter({hasText: text});
  const thenArm = rowWith("if 0x1f < v1318 {").getByRole("button");
  const hash = rowWith("v1364 = keccak256(");
  assert.equal(await hash.count(), 1);
  assert.ok(await hash.isVisible());
  await thenArm.click();
  assert.ok(await hash.isHidden());
  assert.ok(await rowWith("} else {").first().getByRole("button").isVisible());
  await thenArm.press("Enter");

  const outer = rowWith("if evm.calldatasize() >= 4 {").getByRole("button");
  const dispatch = rowWith("match v53 {").getByRole("button");
  const arm = rowWith("0x06fdde03 => {");
  const lineNumber = await arm.getAttribute("data-n");
  await dispatch.press("Space");
  await outer.click();
  assert.ok(await page.locator(".line[hidden]").count() > 96);
  assert.ok(await rowWith("metadata [3081, 3124)").isVisible());

  await page.context().grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.locator("#copy").click();
  await page.getByRole("button", {name: "已复制"}).waitFor();
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  assert.equal(copied, fullText);

  await page.locator("#tab-sourceOrder").click();
  assert.equal(await dispatch.getAttribute("aria-expanded"), "true");
  await page.locator("#tab-structured").click();
  assert.equal(await outer.getAttribute("aria-expanded"), "false");
  await outer.press("Enter");
  assert.equal(await dispatch.getAttribute("aria-expanded"), "false");
  assert.ok(await arm.isHidden());
  await dispatch.click();
  assert.ok(await arm.isVisible());
  assert.equal(await arm.getAttribute("data-n"), lineNumber);
}

test("query a pinned address, fold highlighted code and recover from an empty address", {timeout: 60000}, async (t) => {
  const code = (await readFile(root + fixture, "utf8")).trim();
  const routerCode = (await readFile(root + "Tests/Fixtures/router02.hex", "utf8")).trim();
  let codeReads = 0;
  const rpc = createServer(async (req, res) => {
    let body = "";
    for await (const chunk of req) body += chunk;
    const {id, method, params} = JSON.parse(body);
    let result;
    switch (method) {
      case "eth_chainId": result = "0x1"; break;
      case "eth_getBlockByNumber": result = {number: "0x1234", hash: header}; break;
      case "eth_getCode":
        if (params[1]?.blockHash !== header || params[1]?.requireCanonical !== true) {
          res.writeHead(400).end(); return;
        }
        codeReads++;
        result = params[0] === weth ? "0x" + code : params[0] === router ? "0x" + routerCode :
          params[0] === indirect ? "0x5f3556" + "5b".repeat(129) :
          params[0] === joined ? "0x" + joinedCode :
          params[0] === dynamicBytes ? "0x" + dynamicCode : "0x";
        break;
      default: res.writeHead(400).end(); return;
    }
    res.writeHead(200, {"Content-Type": "application/json"}).end(JSON.stringify({jsonrpc: "2.0", id, result}));
  });
  rpc.listen(0, "127.0.0.1");
  await once(rpc, "listening");
  t.after(() => new Promise((done) => rpc.close(done)));

  const server = spawn(root + ".lake/build/bin/decompile-web", ["127.0.0.1", "0"], {
    cwd: root, env: {...process.env, ETH_RPC_URL: "http://127.0.0.1:" + rpc.address().port},
    stdio: ["ignore", "pipe", "inherit"]
  });
  t.after(() => server.kill());
  const output = createInterface({input: server.stdout});
  const [ready] = await Promise.race([
    once(output, "line"),
    once(server, "exit").then(([code]) => { throw new Error("server exited: " + code); })
  ]);
  output.close();
  const port = /127\.0\.0\.1:(\d+)/.exec(ready)[1];
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 390, height: 844}});
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const expectListing = async (view, args) => {
    await page.waitForFunction((id) => document.querySelector("#tab-" + id).getAttribute("aria-selected") === "true" &&
      document.querySelector("#editor").getAttribute("aria-busy") === "false" && !document.querySelector("#listing").hidden, view);
    const actual = (await page.locator(".line code").allTextContents()).join("\n");
    const expected = execFileSync(root + ".lake/build/bin/decompile", [...args, "--file", fixture], {cwd: root, encoding: "utf8"});
    assert.equal(actual + "\n", expected);
    return actual;
  };

  const firstResult = page.waitForResponse(response => response.url().endsWith("/api/decompile?address=" + weth));
  await page.goto("http://127.0.0.1:" + port + "/decompiler?address=" + weth);
  const metadata = await (await firstResult).json();
  const fullText = await expectListing("structured", []);
  checkReadingWidth(fullText, "WETH structured");
  assert.doesNotMatch(fullText, /\b(?:mload|mstore|mstore8|mcopy)\(|memory\[|cell\[|word_at\(/);
  assert.equal(await page.locator("#block-hash").textContent(), header);
  const colors = await page.evaluate(() => ["kw","prim","reg","num"].map(k => getComputedStyle(document.querySelector("." + k)).color));
  assert.equal(new Set(colors).size, 4);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.equal(await page.locator("#analysis-status").textContent(), "反编译已完成 · 内存值分析已完成");
  assert.match(await page.locator("#analysis-detail").textContent(), /38 个 MLOAD 中，26 个可直接取值/);
  await checkFolding(page, fullText);
  await checkByteLocalHelp(page);
  await checkGeneratorFolding(page, fullText);
  assert.match(fullText, /evm\.sstore\(keccak256\(be32\(v368\) \+\+ be32\(keccak256\(be32\(msg\.sender\) \+\+ be32\(4\)\)\)\), v377\)/);
  assert.match(fullText, /v499 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  assert.match(fullText, /log2\(be32\(msg\.value\),/);
  const withdraw = fullText.split("0x2e1a7d4d => {")[1].split("stop")[0];
  assert.ok(withdraw.includes("log2(be32(v598),"));
  assert.ok(!withdraw.includes("v2716 = mload("));
  assert.match(withdraw, /evm\.call\(\s+gas=\(iszero\(v598\) \* 0x8fc\),\s+target=msg\.sender,\s+value=v598,\s+input_offset=0x60,\s+input_size=0,\s+output_offset=0x60,\s+output_size=0\s+\)/);
  const callRow = page.locator(".line").filter({hasText: "v2724 = evm.call("});
  const outputSize = page.locator(".line code").filter({hasText: /^\s*output_size=0$/}).first();
  await callRow.getByRole("button").click();
  assert.ok(await outputSize.isHidden());
  assert.ok(await page.locator(".line").filter({hasText: "log2(be32(v598),"}).isVisible());
  await callRow.getByRole("button").click();
  assert.ok(await outputSize.isVisible());
  assert.doesNotMatch(withdraw, /word@|otherwise|cell\[/);
  const storageWord = page.locator(".line").filter({hasText: "v1249 = evm.sload(0)"}).getByText("v1249", {exact: true});
  await storageWord.click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 1249/);
  const end = page.locator(".line").filter({hasText: "returnEnd = (0x20 + v290)"});
  await end.scrollIntoViewIfNeeded();
  await end.locator(".reg", {hasText: /^returnEnd$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /返回数据.*结束偏移/);
  const byteValue = page.locator(".line code").filter({hasText: /^\s*bytes\d+ =/}).first();
  await byteValue.scrollIntoViewIfNeeded();
  await byteValue.locator(".reg", {hasText: /^bytes\d+$/}).first().click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值/);
  // The loop must produce its result inside the displayed body. A prebuilt
  // storage_words_at followed by an otherwise empty loop is not sufficient.
  assert.doesNotMatch(fullText, /storage_words_at\(/);
  const byteLoopHeaders = fullText.match(/^\s*for \(i\d+ = 0; i\d+ < wordCount\d+; i\d+ \+= 1\) \{/gm) || [];
  assert.equal(byteLoopHeaders.length, 4);
  const byteLoop = page.locator(".line").filter({hasText: "for (i1366 ="});
  const wordChunk = page.locator(".line code").filter({hasText: /^\s*chunk1366 = be32\(evm\.sload\(add256\(firstKey1366, i1366\)\)\)$/});
  const appended = page.locator(".line code").filter({hasText: /^\s*bytes1366 = bytes1366 \+\+ chunk1366$/});
  await byteLoop.scrollIntoViewIfNeeded();
  assert.ok(await wordChunk.isVisible());
  assert.ok(await appended.isVisible());
  await byteLoop.getByRole("button").click();
  assert.ok(await wordChunk.isHidden());
  assert.ok(await appended.isHidden());
  await byteLoop.getByRole("button").click();
  await appended.locator(".reg", {hasText: /^chunk1366$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /当前这一轮产生/);
  await page.locator("#tab-sourceOrder").click();
  const sourceText = await expectListing("sourceOrder", ["--source-order"]);
  checkReadingWidth(sourceText, "WETH source order");
  assert.doesNotMatch(sourceText, /\b(?:mload|mstore|mstore8|mcopy)\(|memory\[|cell\[|word_at\(/);
  assert.doesNotMatch(sourceText, /storage_words_at\(/);
  assert.equal((sourceText.match(/^\s*for \(i\d+ = 0; i\d+ < wordCount\d+; i\d+ \+= 1\) \{/gm) || []).length, 4);
  await checkGeneratorFolding(page, sourceText);
  await page.locator("#tab-sourceOrder").press("ArrowRight");
  await expectListing("ssa", ["--ssa"]);
  assert.equal(await page.locator(".fold").count(), 0);
  const tail = page.locator(".line").filter({hasText: "@3101 v3101 = DELEGATECALL"});
  await tail.scrollIntoViewIfNeeded();
  await tail.locator(".prim", {hasText: "DELEGATECALL"}).waitFor();
  const entry = page.locator(".line").filter({hasText: "@1644 JUMP "});
  await entry.scrollIntoViewIfNeeded();
  await entry.getByText("in@1403[2]", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /进入 PC 1403.*第 3 项/);
  assert.equal(new URL(page.url()).searchParams.get("view"), "ssa");
  assert.equal(codeReads, 1);
  await page.locator("#address").fill("0x123");
  await page.locator("#address").press("Enter");
  await page.locator("#address-error:visible").waitFor();
  assert.ok(await page.locator("#analysis").isHidden());
  assert.equal(codeReads, 1);
  await page.locator("#address").fill("0x" + "0".repeat(40));
  await page.locator("#address").press("Enter");
  await page.getByText("该地址在所查区块没有运行时字节码。").waitFor();
  assert.ok(await page.locator("#copy").isDisabled());
  await page.getByRole("button", {name:"WETH9"}).click();
  await expectListing("structured", []);
  await page.getByRole("button", {name: "Uniswap V2 Router02"}).click();
  await page.waitForFunction(() => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === "0x7a250d5630b4cf539739df2c5dacb4c659f2488d" &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false");
  assert.equal(await page.locator("#analysis-status").textContent(), "反编译已完成 · 内存值分析已完成");
  assert.match(await page.locator("#analysis-detail").textContent(), /347 个 MLOAD 中，64 个可直接取值/);
  const routerOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(routerOutput, "Router structured");
  assert.ok((routerOutput.match(/return_bytes\(be32\(/g) || []).length >= 2,
    "residual memory erased the existing Router constant returns");
  const capturedSites = new Set([...routerOutput.matchAll(/^\s*v(\d+) = mem\d+\b/gm)].map(match => match[1]));
  assert.ok(capturedSites.size >= 49,
    "new range facts did not become actual read-point value substitutions");
  const largeBlock = page.locator(".line").filter({hasText: "if 0x8803dbee > v18 {"}).getByRole("button");
  await largeBlock.click();
  assert.ok(await page.locator(".line[hidden]").count() > 768);
  assert.ok(await page.locator(".line").filter({hasText: "if 0xc45a0155 > v18 {"}).isVisible());
  await largeBlock.press("Enter");
  assert.doesNotMatch(routerOutput, /(?:stack|in)@\d+\[/);
  assert.match(routerOutput, /v535 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  assert.match(routerOutput, /v12118 = [^\n]+\n\s+require\(v535 != 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2,/);
  assert.match(routerOutput, /if 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2 != msg\.sender \{\n\s+invalid\(0xfe\)\n/);
  assert.doesNotMatch(routerOutput, /evm \{ invalid\(/);
  const invalid = page.locator(".line").filter({hasText: "invalid(0xfe)"}).first();
  await invalid.scrollIntoViewIfNeeded();
  await invalid.locator(".kw", {hasText: /^invalid$/}).waitFor();
  const formal = /    block @(\d+)\([^\n]*?\b(arg\d+)\b/.exec(routerOutput);
  if (formal) {
    const signature = page.locator(".line").filter({hasText: "block @" + formal[1] + "("}).last();
    await signature.scrollIntoViewIfNeeded();
    await signature.getByText(formal[2], {exact: true}).click();
    assert.ok((await page.locator("#symbol-help").textContent()).includes("PC " + formal[1]));
  }
  // A complete scalar region has visible producing assignments. Keep its
  // tooltip coverage independent of Router's conservative memory fallback.
  await page.locator("#address").fill(joined);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", joined);
  const scalarOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(scalarOutput, "Joined scalar structured");
  assert.ok(scalarOutput.includes("mem64 = 0x60") && scalarOutput.includes("mem64 = evm.calldataload(0)"));
  const memJoin = page.locator(".line").filter({hasText: "v22 = mem64"});
  await memJoin.getByText("mem64", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /偏移 64.*当前路径/);
  await page.locator("#address").fill(dynamicBytes);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", dynamicBytes);
  const byteOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(byteOutput, "Dynamic bytes structured");
  assert.equal(byteOutput + "\n", execFileSync(root + ".lake/build/bin/decompile", [dynamicCode], {cwd: root, encoding: "utf8"}));
  assert.match(byteOutput, /bytes\d+ = calldata\[/);
  assert.match(byteOutput, /return_bytes\(bytes\d+\)/);
  assert.doesNotMatch(byteOutput, /calldatacopy\(|memory\[/);
  await page.locator(".line code").filter({hasText: /^return_bytes\(bytes\d+\)$/})
    .locator(".reg", {hasText: /^bytes\d+$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值.*不会重新读取/);
  await page.locator("#address").fill(indirect);
  await page.locator("#address").press("Enter");
  await page.getByText("反编译已完成 · 内存值分析未完成", {exact: true}).waitFor();
  assert.match(await page.locator("#analysis-detail").textContent(), /PC 2.*129 个合法目标.*128.*带后备/);
  assert.ok(await page.locator("#listing").isVisible());

  // This UI-only response exercises signatures that require actual wrapping.
  // The real WETH/dynamic-byte listings above remain checked against the CLI.
  // A continued declaration must keep skip(n) and anonymous-slot positions.
  const blockFirst = Array.from({length: 18}, (_, i) => `arg${i + 1}`);
  const instructionFirst = Array.from({length: 12}, (_, i) => `operand${i + 1}`);
  assert.ok(("    block @700(" + [...blockFirst, "arg19", "skip(3)", "arg20", "_", "arg21"].join(", ") + ")").length > 160);
  assert.ok(("    instruction @701(" + [...instructionFirst, "skip(2)", "operand15"].join(", ") + ")").length > 160);
  const signatureText = [
    "v900 = arg20", "v901 = operand15", "", "source parameters {",
    "    block @700(" + blockFirst.join(", ") + ",",
    "        arg19, skip(3), arg20, _, arg21)",
    "    instruction @701(" + instructionFirst.join(", ") + ",",
    "        skip(2), operand15)", "}"
  ].join("\n");
  checkReadingWidth(signatureText, "Continued parameter fixture");
  const route = new RegExp(`/api/decompile\\?address=${multilineInputs}$`);
  await page.route(route, request => request.fulfill({
    status: 200, contentType: "application/json",
    body: JSON.stringify({...metadata, address: multilineInputs,
      listing: {...metadata.listing, structured: signatureText, sourceOrder: signatureText}})
  }));
  await page.locator("#address").fill(multilineInputs);
  await page.locator("#address").press("Enter");
  await page.waitForFunction(address => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", multilineInputs);
  assert.equal((await page.locator(".line code").allTextContents()).join("\n"), signatureText);
  await page.locator(".line code").filter({hasText: /^v900 = arg20$/})
    .locator(".reg", {hasText: /^arg20$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 700.*第 23 个操作数/);
  await page.locator(".line code").filter({hasText: /^v901 = operand15$/})
    .locator(".reg", {hasText: /^operand15$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 701.*第 15 个操作数/);
  await page.unroute(route);
  assert.deepEqual(errors, []);
});
