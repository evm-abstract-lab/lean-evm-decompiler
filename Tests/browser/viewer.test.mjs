import test from "node:test";
import assert from "node:assert/strict";
import { execFile, spawn } from "node:child_process";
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

function checkSampleBindings(text, view) {
  // This is a necessary definition-presence check, not a scope or semantics
  // proof. In particular it catches old block interfaces referring to words
  // whose definitions were removed after byte-valued memory replacement.
  const code = text.replace(/"(?:\\.|[^"\\])*"|\/\*[\s\S]*?\*\/|\/\/[^\n]*/g, "");
  const names = value => value.match(/\b(?:(?:v|local|bytes|storageHead|length|wordCount|paddedLength|returndata)\d+|region\d+_\d+_\d+)\b/g) || [];
  const frozen = name => /^(?:returndata\d+|region\d+_\d+_\d+)$/.test(name);
  const defined = new Set();
  for (const match of code.matchAll(/^\s*(\w+|\(\s*\w+(?:\s*,\s*\w+)*\s*\))\s*=(?!=)/gm)) {
    for (const name of names(match[1])) if (!frozen(name)) defined.add(name);
  }
  // A snapshot belongs to the same CALL tuple as its success flag. An
  // ordinary assignment or a source signature must not certify a missing
  // call. Names retain their source PC even when the tuple wraps lines.
  for (const match of code.matchAll(/^\s*\(\s*(v(\d+)|_)\s*,\s*(returndata(\d+))\s*\)\s*=\s*evm\.(?:call|delegatecall|staticcall|callcode)\(/gm)) {
    if (match[2]) assert.equal(match[2], match[4],
      `${view} binds a return-data snapshot to another CALL's success flag`);
    defined.add(match[3]);
  }
  // Region references have their own namespace. A backedge may read the
  // previous version of its own phi tuple; presence is necessary, while
  // the Lean availability/edge checks establish its actual lazy scope.
  for (const match of code.matchAll(/^\s*\(\s*region\d+_\d+_\d+(?:\s*,\s*region\d+_\d+_\d+)*\s*\)\s*=\s*phi_bytes\s*\{/gm)) {
    for (const name of names(match[0])) defined.add(name);
  }
  // Source/receive signatures can span lines and contain nested skip(...)
  // fields. A receive field can also have an initializer; only its left side
  // defines a name, so an undeclared RHS cannot certify itself accidentally.
  for (const match of code.matchAll(/\b(?:block|instruction|receive) @\d+\(/g)) {
    const s…7538 tokens truncated…  await checkByteLocalHelp(page, fullText);
  await checkOverlayFolding(page, fullText);
  const detailButton = page.locator("#byte-details");
  const detailLines = fullText.split("\n");
  const detailHead = detailLines.findIndex(line => /^\s*\w+ = (?:layout_checks|overlay_slice)\($/.test(line));
  assert.ok(detailHead >= 0, "WETH must expose its exact remaining layout details");
  const firstLayoutDetail = page.locator(`.line[data-n="${detailHead + 2}"]`);
  assert.ok(await firstLayoutDetail.isVisible());
  await detailButton.click();
  assert.equal(await detailButton.getAttribute("aria-pressed"), "true");
  assert.ok(await firstLayoutDetail.isHidden());
  const builderLine = page.locator(".line").filter({hasText: /bytes\d+ = bytes\d+ \+\+ be32\(evm\.sload\(/}).first();
  assert.ok(await builderLine.isVisible(), "focusing the layout must not hide the byte-producing loop");
  for (const selector of ["06fdde03", "95d89b41"]) {
    const start = detailLines.findIndex(line => line.trim() === `0x${selector} => {`);
    assert.ok(start >= 0, "could not find WETH getter in structured listing");
    const padding = detailLines[start].match(/^\s*/)[0];
    const end = detailLines.findIndex((line, index) => index > start && line === padding + "}");
    assert.ok(end > start, "WETH getter is missing its closing brace");
    const arm = detailLines.slice(start + 1, end);
    assert.ok(arm.some(line => /abi_dynamic_frame\(offset_word=/.test(line)),
      `getter 0x${selector} did not benefit from framing`);
    const shown = await page.locator(".line:not([hidden])").evaluateAll(
      (rows, [lo, hi]) => rows.filter(row => +row.dataset.n - 1 > lo && +row.dataset.n - 1 < hi).length,
      [start, end]);
    assert.ok(shown < arm.length, `getter 0x${selector} did not lose any layout-detail rows`);
    console.log(`WETH ${selector} structured getter: ${shown}/${arm.length} body rows in focused view`);
  }
  await detailButton.click();
  assert.ok(await firstLayoutDetail.isVisible());
  assert.match(fullText, /evm\.sstore\(keccak256\(be32\(v368\) \+\+ be32\(keccak256\(be32\(msg\.sender\) \+\+ be32\(4\)\)\)\), v377\)/);
  assert.match(fullText, /v499 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  assert.match(fullText, /log2\(be32\(msg\.value\),/);
  const withdraw = fullText.split("0x2e1a7d4d => {")[1].split("stop")[0];
  assert.ok(withdraw.includes("log2(be32(v598),"));
  assert.ok(!withdraw.includes("v2716 = mload("));
  // The zero output window does not imply empty returned data. Keep the
  // same call effect and success guard, bind its full immutable snapshot,
  // and fold the actual empty input instead of demanding dead write fields.
  assert.match(withdraw, /\(v2724, returndata2724\) = evm\.call\(\s+gas=\(iszero\(v598\) \* 0x8fc\),\s+target=msg\.sender,\s+value=v598,\s+input_data=empty\s+\)\s+require\(v2724 != 0, failure_data = empty\)/);
  assert.doesNotMatch(withdraw, /input_offset=|input_size=|output_offset=|output_size=/);
  const callRow = page.locator(".line").filter({hasText: "(v2724, returndata2724) = evm.call("});
  const inputData = page.locator(".line code").filter({hasText: /^\s*input_data=empty$/}).first();
  await callRow.getByRole("button").click();
  assert.ok(await inputData.isHidden());
  assert.ok(await page.locator(".line").filter({hasText: "require(v2724 != 0, failure_data = empty)"}).isVisible());
  assert.ok(await page.locator(".line").filter({hasText: "log2(be32(v598),"}).isVisible());
  await callRow.getByRole("button").click();
  assert.ok(await inputData.isVisible());
  await callRow.getByText("returndata2724", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 2724.*完整返回数据快照.*同一元组.*不是 output_size.*后续调用不会改变/);
  await callRow.getByText("v2724", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 2724/);
  assert.doesNotMatch(withdraw, /word@|otherwise|cell\[/);
  const storageWord = page.locator(".line").filter({hasText: "storageHead1249 = evm.sload(0)"}).getByText("storageHead1249", {exact: true});
  await storageWord.click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 1249/);
  const byteValue = page.locator(".line code").filter({hasText: /^\s*bytes\d+ =/}).first();
  await byteValue.scrollIntoViewIfNeeded();
  await byteValue.locator(".reg", {hasText: /^bytes\d+$/}).first().click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值/);
  // The loop must produce its result inside the displayed body. A prebuilt
  // storage_words_at followed by an otherwise empty loop is not sufficient.
  assert.doesNotMatch(fullText, /storage_words_at\(/);
  const byteLoopHeaders = fullText.match(/^\s*for \((i\d+) = 0; \1 < (?:wordCount|v)\d+; \1 \+= 1\) \{/gm) || [];
  // Storage reads construct new values; copying a complete immutable value
  // is the identity and must not reintroduce a second accumulator loop.
  assert.equal(byteLoopHeaders.length, 2);
  assert.doesNotMatch(fullText, /sourceBytes\d+ =|chunk(?:241|794) =/);
  const byteLoop = page.locator(".line").filter({hasText: "for (i1366 ="});
  // The storage read is the append's actual RHS. Do not require one-use key,
  // count or chunk aliases merely to obtain foldable rows or help tokens.
  const appended = page.locator(".line code").filter({hasText:
    /^\s*(bytes\d+) = \1 \+\+ be32\(evm\.sload\(add256\(v1364, i1366\)\)\)$/});
  assert.equal(await appended.count(), 1);
  await byteLoop.scrollIntoViewIfNeeded();
  assert.ok(await appended.isVisible());
  await byteLoop.getByRole("button").click();
  assert.ok(await appended.isHidden());
  await byteLoop.getByRole("button").click();
  await appended.locator(".reg", {hasText: /^bytes\d+$/}).first().click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值/);
  stage("WETH unrestricted structured interactions passed");
  await page.locator("#tab-sourceOrder").click();
  stage("WETH unrestricted source selected");
  const sourceText = await expectListing("sourceOrder", ["--source-order"]);
  prefetchListing(["--ssa"], "unrestricted");
  checkReadingWidth(sourceText, "WETH source order");
  checkSampleBindings(sourceText, "WETH source order");
  assert.doesNotMatch(sourceText, /\b(?:mload|mstore|mstore8|mcopy)\(|memory\[|cell\[|word_at\(/);
  assert.doesNotMatch(sourceText, /storage_words_at\(/);
  assert.equal((sourceText.match(/^\s*for \((i\d+) = 0; \1 < (?:wordCount|v)\d+; \1 \+= 1\) \{/gm) || []).length, 2);
  assert.doesNotMatch(sourceText, /sourceBytes\d+ =|chunk(?:241|794) =/);
  assert.doesNotMatch(sourceText, /bytes_generate\(/);
  await checkByteLocalHelp(page, sourceText);
  await checkOverlayFolding(page, sourceText);
  stage("WETH unrestricted source interactions passed");
  await page.locator("#tab-sourceOrder").press("ArrowRight");
  stage("WETH unrestricted SSA selected");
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
  stage("empty-address recovery passed");
  // The same runtime has two reading projections. A profile change must not
  // reuse the other profile's cached listing, whereas changing only the tab
  // (including history navigation) can reuse the current response.
  const readsBeforeContext = codeReads;
  prefetchListing([], "evm64");
  const boundedResult = waitForDecompile(weth, "evm64");
  stage("WETH bounded request");
  await page.locator("#reading-context").selectOption("evm64");
  const boundedMetadata = await (await boundedResult).json();
  stage("WETH bounded response");
  const boundedText = await expectListing("structured", []);
  prefetchListing(["--source-order"], "evm64");
  assert.equal(boundedMetadata.listing.readingContext, "evm64");
  assert.equal(boundedMetadata.listing.codeHash, metadata.listing.codeHash);
  assert.equal(boundedMetadata.blockHash, metadata.blockHash);
  assert.equal(new URL(page.url()).searchParams.get("context"), null);
  assert.equal(new URL(page.url()).searchParams.get("view"), null);
  assert.match(boundedText, /^\/\/ Reading assumptions: Osaka; fresh invocation; entry\.gas < 2\^64\.$/m);
  checkReadingWidth(boundedText, "WETH bounded structured");
  checkSampleBindings(boundedText, "WETH bounded structured");
  checkTransferCopies(boundedText);
  checkBoundedStringGetters(boundedText);
  assert.equal(codeReads, readsBeforeContext + 1);
  await page.locator("#tab-sourceOrder").click();
  const boundedSource = await expectListing("sourceOrder", ["--source-order"]);
  checkReadingWidth(boundedSource, "WETH bounded source order");
  checkSampleBindings(boundedSource, "WETH bounded source order");
  assert.doesNotMatch(boundedSource, /overlay_slice\(|layout_checks\(/,
    "bounded source-order listing restored an unreachable layout fallback");
  assert.equal(new URL(page.url()).searchParams.get("view"), "sourceOrder");
  assert.equal(new URL(page.url()).searchParams.get("context"), null);
  assert.equal(codeReads, readsBeforeContext + 1);
  stage("history back to bounded structured requested");
  await page.goBack();
  stage("history back to bounded structured navigated");
  assert.equal(await readListing("structured"), boundedText);
  assert.equal(await page.locator("#reading-context").inputValue(), "evm64");
  assert.equal(codeReads, readsBeforeContext + 1, "tab history unnecessarily refetched the runtime");
  stage("history back to bounded structured matched");
  const previousContext = waitForDecompile(weth, "unrestricted");
  await page.goBack();
  stage("history back to unrestricted navigated");
  assert.equal((await (await previousContext).json()).listing.readingContext, "unrestricted");
  stage("history back to unrestricted response");
  assert.equal(await readListing("structured"), fullText);
  assert.equal(await page.locator("#reading-context").inputValue(), "unrestricted");
  assert.equal(new URL(page.url()).searchParams.get("context"), "unrestricted");
  stage("history back to unrestricted matched");
  const nextContext = waitForDecompile(weth, "evm64");
  await page.goForward();
  stage("history forward to bounded navigated");
  assert.equal((await (await nextContext).json()).listing.readingContext, "evm64");
  stage("history forward to bounded response");
  assert.equal(await readListing("structured"), boundedText);
  assert.equal(await page.locator("#reading-context").inputValue(), "evm64");
  assert.equal(codeReads, readsBeforeContext + 3);
  stage("history forward to bounded matched");
  const restoredContext = waitForDecompile(weth, "unrestricted");
  await page.locator("#reading-context").selectOption("unrestricted");
  stage("WETH unrestricted restoration selected");
  assert.equal((await (await restoredContext).json()).listing.readingContext, "unrestricted");
  stage("WETH unrestricted restoration response");
  assert.equal(await readListing("structured"), fullText);
  assert.equal(new URL(page.url()).searchParams.get("context"), "unrestricted");
  assert.equal(codeReads, readsBeforeContext + 4);
  stage("WETH unrestricted restoration matched");
  prefetchListing([], "unrestricted", "Tests/Fixtures/router02.hex");
  stage("Router request");
  await page.getByRole("button", {name: "Uniswap V2 Router02"}).click();
  await page.waitForFunction(() => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === "0x7a250d5630b4cf539739df2c5dacb4c659f2488d" &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false");
  stage("Router response rendered");
  assert.equal(await page.locator("#analysis-status").textContent(), "反编译已完成 · 内存值分析已完成");
  assert.match(await page.locator("#analysis-detail").textContent(), /347 个 MLOAD 中，64 个可直接取值/);
  const routerOutput = await expectListing("structured", [], "Tests/Fixtures/router02.hex");
  prefetchListing(["--source-order"], "unrestricted", "Tests/Fixtures/router02.hex");
  checkReadingWidth(routerOutput, "Router structured");
  checkSampleBindings(routerOutput, "Router structured");
  assert.ok((routerOutput.match(/return_bytes\(be32\(/g) || []).length >= 2,
    "residual memory erased the existing Router constant returns");
  const capturedSites = new Set([...routerOutput.matchAll(/^\s*v(\d+) = mem\d+\b/gm)].map(match => match[1]));
  // Regression.corpus checks all 48 original PCs against the actual byte
  // claims and final projection: 19 captures, four literal aliases and 25
  // recovered address reads made dead by byte-valued consumers. Check those
  // same rendering outcomes here, rather than requiring dead temporaries to
  // reappear or letting an unrelated capture satisfy a count threshold.
  const retainedReads = [9284, 11785, 14863, 17622, 17665, 18490, 21289,
    10055, 10098, 11865, 11958, 12024, 12215, 12287, 12304, 12376, 15142, 15181, 15270];
  for (const pc of retainedReads) assert.ok(capturedSites.has(String(pc)),
    `Router lost the live scalar-field capture at ${pc}`);
  const eliminatedReads = [5119, 6447, 10956, 12613, 3572, 3661, 5205, 6533,
    9905, 9994, 10199, 11037, 11085, 11216, 11290, 11336, 11357, 11637, 11726,
    12094, 12699, 19659, 19731, 19760, 19832, 20755, 20827, 20880, 20952];
  for (const pc of eliminatedReads) assert.doesNotMatch(routerOutput, new RegExp(`\\bv${pc}\\b`),
    `Router restored a constant or dead source-word temporary at ${pc}`);
  // The next live read after the formerly unconsumed 11937 still captures
  // mem64 before its memory-writing consumer.
  assert.doesNotMatch(routerOutput, /^\s*v11937 =/m);
  assert.match(routerOutput, /v11958 = mem64\n\s+mstore\(v11958,/);
  const largeBlock = page.locator(".line").filter({hasText: "if 0x8803dbee > v18 {"}).getByRole("button");
  await largeBlock.click();
  assert.ok(await page.locator(".line[hidden]").count() > 768);
  assert.ok(await page.locator(".line").filter({hasText: "if 0xc45a0155 > v18 {"}).isVisible());
  await largeBlock.press("Enter");
  assert.doesNotMatch(routerOutput, /(?:stack|in)@\d+\[/);
  // Exercise the scalar/byte boundary on the real regression reported by the
  // reader. Generic Lean fixtures separately test aliases, use multiplicity,
  // physical GAS adjacency, and return-data changes across every call family.
  assert.match(routerOutput, /bytes20278 = be32\(v3374\)/);
  assert.match(routerOutput, /mstore\(0x84, v3374\)/);
  assert.match(routerOutput, /bytes20286 = be32\(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2\)/);
  checkRouterCallSnapshots(routerOutput);
  const routerCall = page.locator(".line").filter({hasText: "(v20373, returndata20373) = evm.staticcall("}).first();
  await routerCall.scrollIntoViewIfNeeded();
  await routerCall.locator(".reg", {hasText: /^returndata20373$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 20373.*完整返回数据快照.*同一元组/);
  await checkRegionHelp(page, routerOutput);
  await checkCompactImageHelp(page, routerOutput);
  assert.doesNotMatch(routerOutput, /^\s*v(?:20273|20281|20372|20398) =/m);
  assert.match(routerOutput, /v535 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  // A required block interface may copy these already sampled arguments
  // between the read and guard. Permit only this exact pure tuple, so a new
  // read or effect cannot silently cross the original ordering boundary.
  assert.match(routerOutput, /v12118 = [^\n]+\n(?:[ \t]+\(local\d+, local\d+\) = \(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2, v535\)\n)?[ \t]+require\(v535 != 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2,/);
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
  await page.locator("#tab-sourceOrder").click();
  stage("Router source selected");
  const routerSource = await expectListing("sourceOrder", ["--source-order"], "Tests/Fixtures/router02.hex");
  checkReadingWidth(routerSource, "Router source order");
  checkSampleBindings(routerSource, "Router source order");
  await checkRegionHelp(page, routerSource);
  await page.locator("#tab-structured").click();
  stage("Router interactions passed; joined scalar fixture requested");
  // A complete scalar region has visible producing assignments. Keep its
  // tooltip coverage independent of Router's conservative memory fallback.
  await page.locator("#address").fill(joined);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", joined);
  stage("joined scalar fixture ready");
  const scalarOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(scalarOutput, "Joined scalar structured");
  assert.ok(scalarOutput.includes("mem64 = 0x60") && scalarOutput.includes("mem64 = evm.calldataload(0)"));
  const memJoin = page.locator(".line").filter({hasText: "v22 = mem64"});
  await memJoin.getByText("mem64", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /偏移 64.*当前路径/);
  const dynamicExpected = prefetchCLI([dynamicCode], [], "unrestricted");
  stage("joined scalar interactions passed; dynamic bytes fixture requested");
  await page.locator("#address").fill(dynamicBytes);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", dynamicBytes);
  stage("dynamic bytes fixture ready; awaiting complete CLI output");
  const byteOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(byteOutput, "Dynamic bytes structured");
  assert.equal(byteOutput + "\n", await expectedText(dynamicExpected));
  stage("dynamic bytes full CLI comparison passed");
  assert.match(byteOutput, /bytes\d+ = calldata\[/);
  assert.match(byteOutput, /return_bytes\(bytes\d+\)/);
  assert.doesNotMatch(byteOutput, /calldatacopy\(|memory\[/);
  await page.locator(".line code").filter({hasText: /^return_bytes\(bytes\d+\)$/})
    .locator(".reg", {hasText: /^bytes\d+$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值.*不会重新读取/);
  stage("dynamic bytes interactions passed; indirect fixture requested");
  await page.locator("#address").fill(indirect);
  await page.locator("#address").press("Enter");
  await page.getByText("反编译已完成 · 内存值分析未完成", {exact: true}).waitFor();
  assert.match(await page.locator("#analysis-detail").textContent(), /PC 2.*129 个合法目标.*128.*带后备/);
  assert.ok(await page.locator("#listing").isVisible());
  stage("indirect fixture ready");

  // This UI-only response exercises signatures that require actual wrapping.
  // The real WETH/dynamic-byte listings above remain checked against the CLI.
  // A continued declaration must keep skip(n) and anonymous-slot positions.
  const blockFirst = Array.from({length: 18}, (_, i) => `arg${i + 1}`);
  const instructionFirst = Array.from({length: 12}, (_, i) => `operand${i + 1}`);
  assert.ok(("    block @700(" + [...blockFirst, "arg19", "skip(3)", "arg20", "_", "arg21"].join(", ") + ")").length > 160);
  assert.ok(("    instruction @701(" + [...instructionFirst, "skip(2)", "operand15"].join(", ") + ")").length > 160);
  const signatureText = [
    "v900 = arg20", "v901 = operand15", "returnEnd = 0x80", "", "source parameters {",
    "    block @700(" + blockFirst.join(", ") + ",",
    "        arg19, skip(3), arg20, _, arg21)",
    "    instruction @701(" + instructionFirst.join(", ") + ",",
    "        skip(2), operand15)", "}", "",
    // Keep ordinary standalone ] folding covered alongside the real WETH
    // overlays, whose shared-prefix form has a conditional continuation.
    "byteLayout904_0 = layout_checks(",
    "    nat(0) <= nat(1),",
    "    nat(1) <= nat(2)",
    ")",
    "bytes902 = be32(0)",
    "chunk906 = be32(1)",
    "bytePart905_0 = pad_right_32(pad_slice(bytes902, 0, 1))",
    "bytePart903_0 = overlay_slice(",
    "    start=0, length=0x20,",
    "    background=empty, writes=[",
    "        linear(at=0, data=bytes902),",
    "        word_starts_wrap(at=0x20, data=bytes902),",
    "    ]",
    ")",
    "return_bytes(bytePart903_0)"
  ].join("\n");
  checkReadingWidth(signatureText, "Continued parameter fixture");
  const route = new RegExp(`/api/decompile\\?address=${multilineInputs}&context=unrestricted$`);
  await page.route(route, request => request.fulfill({
    status: 200, contentType: "application/json",
    body: JSON.stringify({...metadata, address: multilineInputs,
      listing: {...metadata.listing, structured: signatureText, sourceOrder: signatureText}})
  }));
  stage("multiline fixture requested");
  await page.locator("#address").fill(multilineInputs);
  await page.locator("#address").press("Enter");
  await page.waitForFunction(address => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", multilineInputs);
  assert.equal((await page.locator(".line code").allTextContents()).join("\n"), signatureText);
  stage("multiline fixture ready and matched");
  await checkOverlayFolding(page, signatureText, false);
  const padPrimitive = page.locator(".line code").filter({hasText: /^bytePart905_0 =/})
    .locator(".prim", {hasText: /^pad_right_32$/});
  await padPrimitive.click();
  assert.match(await page.locator("#symbol-help").textContent(), /右侧追加最少的零字节.*32 的倍数.*空序列.*已经对齐.*保持原样/);
  await page.locator(".line code").filter({hasText: /^chunk906 =/})
    .locator(".reg", {hasText: /^chunk906$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /当前这一轮产生/);
  const guardHeading = page.locator(".line").filter({hasText: "byteLayout904_0 = layout_checks("});
  const guardOperand = page.locator(".line").filter({hasText: "nat(0) <= nat(1),"});
  const guardClose = page.locator(`.line[data-n="${signatureText.split("\n").findIndex(line => line === "    nat(1) <= nat(2)") + 2}"]`);
  const afterGuard = page.locator(".line").filter({hasText: "bytes902 = be32(0)"});
  await guardHeading.scrollIntoViewIfNeeded();
  await guardHeading.getByRole("button").click();
  assert.ok(await guardOperand.isHidden());
  assert.ok(await guardClose.isHidden(), "folded layout checks left their closing ) visible");
  assert.ok(await afterGuard.isVisible());
  await guardHeading.getByRole("button").click();
  assert.ok(await guardOperand.isVisible());
  assert.ok(await guardClose.isVisible());
  await page.locator("#byte-details").click();
  assert.equal(await page.locator("#byte-details").getAttribute("aria-pressed"), "true");
  assert.ok(await guardOperand.isHidden(), "layout details did not fold the explicit multi-condition guard");
  assert.ok(await guardClose.isHidden());
  assert.ok(await afterGuard.isVisible());
  await page.locator("#byte-details").click();
  assert.ok(await guardOperand.isVisible());
  assert.ok(await guardClose.isVisible());
  await page.locator(".line code").filter({hasText: /^v900 = arg20$/})
    .locator(".reg", {hasText: /^arg20$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 700.*第 23 个操作数/);
  await page.locator(".line code").filter({hasText: /^v901 = operand15$/})
    .locator(".reg", {hasText: /^operand15$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 701.*第 15 个操作数/);
  // Byte-valued RETURN may remove the old end-pointer variable entirely.
  // Keep this tooltip regression on an explicit synthetic producer instead.
  await page.locator(".line code").filter({hasText: /^returnEnd = 0x80$/})
    .locator(".reg", {hasText: /^returnEnd$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /返回数据.*结束偏移/);
  await page.unroute(route);
  assert.deepEqual(errors, []);
  stage("all browser assertions passed");
});
