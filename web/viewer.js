const $ = (id) => document.getElementById(id);
const input = $("address");
const tabs = Array.from(document.querySelectorAll("[role=tab]"));
const examples = Array.from(document.querySelectorAll("[data-address]"));
const firstAddress = examples[0].dataset.address;
const views = new Set(tabs.map((tab) => tab.dataset.view));
const words = new Set("if else for let yield require on_fail switch match case goto next continue break return_bytes revert_bytes stop invalid enter block dispatch split entries receive source parameters instruction otherwise from lazy value".split(" "));
const numberFormat = new Intl.NumberFormat("en-US");
const names = new Map(examples.map((button) => [button.dataset.address.toLowerCase(), button.textContent]));
let view = "structured";
let readingContext = "evm64";
let memoryDetail = "adaptive";
let address = firstAddress;
let data = null;
let controller;
let renderVersion = 0;
let inputOrigins = new Map();
let visibleChunks;
let copyTimer;
const foldedByView = new Map();

function setUrl(mode) {
  if (!mode) return;
  const url = new URL(location.href);
  url.searchParams.set("address", address);
  if (view === "structured") url.searchParams.delete("view");
  else url.searchParams.set("view", view);
  if (readingContext === "evm64") url.searchParams.delete("context");
  else url.searchParams.set("context", readingContext);
  if (memoryDetail === "adaptive") url.searchParams.delete("detail");
  else url.searchParams.set("detail", memoryDetail);
  if (url.href !== location.href) history[mode](null, "", url);
}

function syncTabs() {
  for (const tab of tabs) {
    const selected = tab.dataset.view === view;
    tab.setAttribute("aria-selected", String(selected));
    tab.tabIndex = selected ? 0 : -1;
    if (selected) $("listing").setAttribute("aria-labelledby", tab.id);
  }
}

function state(message) {
  ++renderVersion;
  visibleChunks?.disconnect();
  data = null;
  foldedByView.clear();
  $("symbol-help").hidden = true;
  clearTimeout(copyTimer);
  $("byte-details").hidden = true;
  $("copy").disabled = true;
  $("copy").textContent = "复制代码";
  $("listing").hidden = true;
  $("lines").replaceChildren();
  $("notice").textContent = message;
  $("notice").hidden = false;
  $("provenance").hidden = true;
  $("analysis").hidden = true;
  for (const id of ["result-meta", "source-id", "line-count", "analysis-status", "analysis-detail", "analysis-time"]) $(id).textContent = "";
}

function tokenClass(word) {
  if (word.startsWith("//") || word.startsWith("/*")) return "comment";
  if (word.startsWith('"')) return "str";
  if (/^(0[xX]|\d)/.test(word)) return "num";
  if (words.has(word)) return "kw";
  if (/^(?:(?:v|mem|bytes|returndata|packed|packet|frame|field|head|buffer|array|move|output|written|resultBytes)\d+$|region\d+_\d+_\d+$|(?:in|stack|word|bytes)@)/.test(word) || inputOrigins.has(word) || roleName(word)) return "reg";
  if (/^(?:@\d|L\d+$|(?:join|loop)_\d+$|metadata$|data$)/.test(word)) return "symbol";
  if (["be32","decode32","word_at","cell","preimage","choice","forward","low8","slice","phi","code_at",
       "mload","mstore","mstore8","mcopy","calldatacopy","codecopy","returndatacopy","extcodecopy",
       "pad_slice","pad_right_32","zero_bytes","byte","byte_at","storage_words_at",
       "bytes_generate","word_scatter_index","nat","length","add256",
       "return_data_slice","check_return_data_range","overlay_slice","overlay_image","patch_window","linear","word_starts_wrap",
       "phi_bytes","prefix","uint256","layout_checks","abi_dynamic_frame","word_array_at","words32","word_after_stores"].includes(word)) return "prim";
  if (Object.hasOwn(primitiveHelp, word)) return "prim";
  if (word === "evm" || word.includes(".") || /^[A-Z][A-Z0-9_]*$/.test(word)) return "prim";
  return "";
}

const roles = {
  storageHead: "实际 SLOAD 采样的 32 字节存储头。后续低位判断和长度计算复用此值，不会重新读取 storage。",
  length: "从存储头按原指令的掩码和除法计算出的字节长度。后续短、长内容路径仍由显示的条件决定。",
  paddedLength: "向上对齐到 32 字节的字节跨度，供布局和长度检查复用；保留原指令中的 256 位算术。",
  bytes: "在此处构造或采样的字节值。循环里的 bytesN = bytesN ++ chunkN 表示每轮追加一个片段，循环退出后使用完整结果。引用这个值不会重新读取内存、storage 或已经变化的 returndata。bytes_generate(n, i => ...) 仅用已保存的值计算第 i 个字节；pad_slice 对超出字节值长度的部分补零。",
  firstKey: "这个字节构造循环的初始 storage key，在进入循环时绑定。add256 保留 EVM 的 256 位加法回绕。",
  wordCount: "按原长度表达式计算出的 32 字节片段数，或字节构造循环在入口绑定的迭代数；后测源循环的摘要计数包含至少一次迭代。",
  i: "当前循环或字节生成式的局部索引，从 0 开始。iN 是构造循环的迭代编号，bytes_generate 中的 i 是结果字节的索引。",
  chunk: "当前这一轮产生的字节片段，随后通过 ++ 追加到循环的结果值。",
  sourceBytes: "复制循环开始前已经采样的不可变源字节值。每轮读取它的一段，目标写入和后续调用不会改变这个源快照。",
  byteAddress: "当前字节查询中的自然数地址公式，局部绑定一次后供条件表达式复用；引用它不会读取内存。",
  byteStart: "当前已知写入的自然数起点，只在这个局部字节选择表达式内使用。",
  byteOffset: "当前查询字节相对于已知写入起点的自然数偏移，在区间条件成立时用于索引捕获的字节值。",
  byteScalar: "当前计算点共享的标量表达式。只在已经进入的分支中定义，后续引用复用这个值。",
  bytePart: "由已捕获的值计算出的字节片段。分支在对应路径上赋值，汇合后直接使用结果。",
  byteIndex: "bytes_generate 内从 0 开始的局部字节索引；yield 给出这一位置的结果字节。",
  byteChoice: "当前字节查询的结果。条件分支按写入覆盖关系选中来源，随后由 yield 交给生成式。",
  byteSource: "按模地址字起点计算的来源索引；none 表示这次写入没有覆盖当前查询字节。",
  lastWord: "复制循环最近一轮实际写入的 32 字节值。循环出口的尾字读取使用这个捕获值；引用变量本身不会再次读取内存。",
  returnEnd: "返回数据在 EVM 内存里的结束偏移（右端不含）。RETURN 用此值减去起点计算长度。",
  revertEnd: "回退数据在 EVM 内存里的结束偏移（右端不含）。REVERT 用此值减去起点计算长度。",
  returnOffset: "RETURN 读取数据时使用的内存起点。",
  revertOffset: "REVERT 读取数据时使用的内存起点。",
  returnSize: "RETURN 读取的字节数。",
  revertSize: "REVERT 读取的字节数。",
  memoryOffset: "内存读写指令使用的字节偏移。",
  storageKey: "持久存储指令使用的槽键。",
  jumpTarget: "跳转指令从操作数栈取得的目标字节偏移。",
  local: "反编译器为代码段之间传递的值起的局部名。取值见当前路径上最近一次赋值。",
  value: "沿当前控制流边传递的 SSA 值。取值见进入该代码段的赋值。"
};
const primitiveHelp = {
  layout_checks: "括号内的自然数布局条件必须全部成立。否则进入原样字节覆盖回退，不假定地址不会回绕。",
  abi_dynamic_frame: "按顺序拼接已捕获的偏移字、长度字及 payload；不补写 padding，也不把字节解释成 UTF-8。",
  pad_right_32: "保留原字节序列，在右侧追加最少的零字节，使总长度成为 32 的倍数。空序列和长度已经对齐的序列保持原样；只使用已捕获的字节值。",
  overlay_slice: "不可变字节覆盖表的精确切片。writes 按从旧到新顺序列出，每个地址采用最后覆盖它的片段；未覆盖位置取 background 的补零字节。只使用已捕获的值，不重新读取 EVM 内存或 storage。",
  "memory.copyCalldataWords": "按实际 count×32 从 calldata 复制长度前缀数组。按源顺序保留游标、长度头和末尾的整字清零。",
  "memory.copyReturnBytes": "把这次调用的返回字节复制到长度头之后，游标按原程序对齐。",
  "memory.clearFromCalldataEnd": "源偏移是 CALLDATASIZE 字。在输入长度能用 EVM 字表示时，越界读取为零。",
  "memory.reserveWords": "依次写入数组长度头和下一游标。元素由后续操作初始化。",
  "memory.cursorFrame": "记录实际字段写入并重读游标。字段碰到游标时，start 和 data 使用覆盖后的值。",
  "memory.abiFrame": "已逐字节验证该调用输入或返回输入等于列出的静态 ABI 字段。",
  "memory.buildSelectorBytes": "构造带长度头的字节串。选择器最后写入，保留同一字中原来的低 28 字节。",
  "memory.beginDynamicABI": "记录动态 ABI 的选择器、固定参数和首个尾部偏移。后续写入实际的长度和数据。",
  "memory.copyWord": "从当前源位置采样整字后写入目标。前一轮覆盖的源字节会被本轮读到。",
  "memory.copyMaskedWord": "从源字复制未被 preserve 掩码覆盖的位，其余位保留目标字原值。",
  "memory.clearWordBits": "读取并保留目标字的其余位，只清除掩码指定的位。",
  "memory.writeSelector": "保留低 28 字节并写入 4 字节选择器，同时保留原整字写入的范围。",
  cursor_after_output: "从调用前的游标和实际写回的返回字节前缀重建游标。短返回保留未写入字节。",
  "abi.returnWordOrFrame": "在调用后游标指向的位置取一个字。被写回前缀覆盖的字节来自本次返回，其余来自调用前的帧。",
  "abi.outputBuffer": "记录这段编码循环每次实际写出的字，跟踪连续覆盖区间和游标。read 在覆盖完整时直接取这些字节，否则读取原内存窗口。",
  "memory.bytesObjectAt": "此路径保留指定地址的旧内存版本。length 和 word 在原读点取值，空返回路径也保留真实的内存字节。",
  word_array_at: "把物理地址表示成长度头之后第 i 个 32 字节元素。地址按 EVM 字运算计算，读写仍作用于原内存。",
  words32: "在不可变区域的字节长度内按 32 字节取一个元素，保留边界补零与原索引计算。",
  word_after_stores: "从先前的字值开始，按发生顺序合并各次写入的覆盖字节，重建这一读点的值。",
  "abi.encodePacked": "按字段的实际宽度顺序拼接字节。address 取低 20 字节，bytes32 保留整字。",
  "memory.allocatePacked": "此处已验证哈希输入等于打包值。操作保留长度头、游标更新和最后一次 MSTORE 写到尾端以后的字节。",
  "memory.packWords": "按真实字写入、重新读取游标和长度。字段可能与游标槽相交，data 给出这种情况下的实际哈希输入。",
  "abi.errorFrame": "从入口内存和编码器的相对写入计算真实回滚字节。游标可能被覆盖，未写的填充保留原值。",
  "abi.match_static": "按实际输入的选择器及精确长度识别静态 ABI 字段，匹配失败保留完整原始输入。",
  "abi.encodeWithSelector": "按顺序编码四字节选择器和已恢复的完整 ABI 字。",
  overlay_image: "在不可变 background 上按从旧到新顺序覆盖 writes，得到新的完整字节图像。长度保留原图像与各写入终点的最大值，空片段也可能扩展长度；不会重新读取 EVM 内存。",
  patch_window: "把 before 从 base 开始放置，再从 at 覆盖 data，最后取 base 开始、length 长的补零切片。使用自然数地址，保留未被覆盖的旧字节；只计算已捕获的值，不读取或写入 EVM 内存。",
  phi_bytes: "按实际到达的前驱选择 lazy 分支，先用进入本块之前的旧版本计算全部 yield 字节值，再同时绑定左侧区域元组。未选择的分支不求值；它本身不读取或写入 EVM 内存。",
  prefix: "取不可变字节值的前至多指定数量的字节。实际返回较短时不补零，所以 CALL 的短输出不会覆盖内存窗口剩下的旧尾部。",
  return_data_slice: "从标明的返回数据快照或当前指令检查点截取字节。源范围越界会失败，长度为零也仍检查偏移；后续 CALL 不会改变已经捕获的字节值。",
  linear: "将已捕获的字节片段从 at 指定的自然数地址连续放置；字节地址不回绕。",
  word_starts_wrap: "逐个放置 32 字节片段，各片段的起点按 2^256 回绕；同一个片段内部仍使用连续自然数地址，不把越过 2^256 的尾字节绕回零。"
};
function roleName(word) {
  const name = word.replace(/\d+(?:_\d+)?$/, "");
  // The generated lengthN value is a register; length(...) remains the
  // byte-length primitive, with its own syntax highlighting.
  if (["storageHead", "length", "paddedLength"].includes(name) && !/\d+$/.test(word)) return "";
  return Object.hasOwn(roles, name) ? roles[name] : "";
}
// Read the sparse SSA signatures printed alongside this very listing.
// This index supplies help text only; the program remains available verbatim.
function declaredInputs(listing) {
  const inputs = new Map();
  const header = "\nsource parameters {\n";
  const start = listing.lastIndexOf(header);
  if (start < 0) return inputs;
  function record(declaration) {
    const site = /^    (block|instruction) @(\d+)\((.*)\)$/.exec(declaration);
    if (!site) return;
    let position = 0;
    for (const column of site[3].split(/,\s*/)) {
      const skip = /^skip\((\d+)\)$/.exec(column);
      if (skip) { position += Number(skip[1]); continue; }
      ++position;
      if (column === "_") continue;
      const point = site[1] === "block" ? "进入该代码块时传入的第 " : "这条指令执行前取得的第 ";
      inputs.set(column, "PC " + site[2] + " · " + point + position + " 个操作数。");
    }
  }
  // Reading layout may wrap a long signature. Reassemble only its indented
  // continuation lines; do not infer argument positions from displayed rows.
  let declaration = "";
  for (const line of listing.slice(start + header.length).split("\n")) {
    if (/^    (?:block|instruction) @\d+\(/.test(line)) {
      record(declaration);
      declaration = line;
    } else if (declaration && /^ {8}\S/.test(line)) {
      declaration += " " + line.trim();
    } else {
      record(declaration);
      declaration = "";
      if (line === "}") break;
    }
  }
  record(declaration);
  return inputs;
}

function symbolHelp(word) {
  const object = /^(packet|frame|field|head|buffer|array|move|output|written|resultBytes)(\d+)$/.exec(word);
  if (object) {
    const meaning = {packet: "选择器字节对象", frame: "ABI 输入帧", field: "写入时捕获的 ABI 字段", head: "动态 ABI 头",
      buffer: "长度前缀复制结果", array: "数组分配结果", move: "这次复制或掩码更新的源结果", output: "按实际写入累积的输出缓冲区", written: "实际写入的字", resultBytes: "按实际前驱选择的返回字节对象"};
    return "PC " + object[2] + " 的" + meaning[object[1]] + "。";
  }
  const packed = /^packed(\d+)$/.exec(word);
  if (packed) return "PC " + packed[1] + " 的打包分配结果，data 为实际哈希输入，next 为写回的游标。";
  if (/^mem\d+$/.test(word)) return "原内存偏移 " + word.slice(3) + " 对应的 32 字节捕获值。取值见当前路径最近一次显式赋值；使用此变量不读取内存，仍需保留的内存写入另由 mstore 等操作表示。";
  const returned = /^returndata(\d+)$/.exec(word);
  if (returned) return "PC " + returned[1] + " 的 CALL 返回到调用方时绑定的完整返回数据快照，与同一元组的成功标志对应。失败也可能包含 REVERT 数据；它不是 output_size 指定的写回窗口，后续调用不会改变此快照。";
  const region = /^region(\d+)_(\d+)_(\d+)$/.exec(word);
  if (region) return "进入块 PC " + region[1] + " 时由 phi_bytes 同时绑定的区域字节版本（上下文 " + region[2] + "，槽 " + region[3] + "）。回边先读取上一轮的旧版本，再一起绑定下一轮；引用此值不会重新读取内存。";
  const memory = /^(word|bytes)@(\d+)$/.exec(word);
  if (memory) return "PC " + memory[2] + " 最近一次在当前执行路径上写入的" +
    (memory[1] === "word" ? " 32 字节大端值。" : "字节片段。");
  const storageValue = /^(storageHead|length|paddedLength)(\d+)$/.exec(word);
  if (storageValue) return "PC " + storageValue[2] + " 的源指令产生的值。" + roles[storageValue[1]];
  if (inputOrigins.has(word)) return inputOrigins.get(word);
  const ref = /^(in|stack)@(\d+)\[(\d+)\]$/.exec(word);
  if (ref) {
    const position = ref[3] === "0" ? "它是操作数栈的栈顶值" : "它是从操作数栈顶往下数的第 " + (Number(ref[3]) + 1) + " 项";
    return (ref[1] === "in" ? "进入 PC " + ref[2] + " 的代码块时" : "执行 PC " + ref[2] + " 的指令前") +
      "，" + position + "。";
  }
  if (/^v\d+$/.test(word)) return "PC " + word.slice(1) + " 的源指令产生的值。";
  return roleName(word);
}

function span(parent, value, category) {
  if (!parent) return;
  const el = document.createElement("span");
  el.className = category;
  el.textContent = value;
  if (category === "reg") el.title = symbolHelp(value);
  else if (Object.hasOwn(primitiveHelp, value)) el.title = primitiveHelp[value];
  parent.append(el);
}

function paintLine(line, node, comment) {
  let pos = 0;
  if (comment) {
    const end = line.indexOf("*/");
    if (end < 0) { span(node, line, "comment"); return true; }
    pos = end + 2;
    span(node, line.slice(0, pos), "comment");
  }
  const tokens = /\/\/.*|\/\*.*?(?:\*\/|$)|"(?:\\.|[^"\\])*"?|\b(?:in|stack)@\d+\[\d+\]|\b(?:word|bytes)@\d+|@\d+|\b0[xX][\da-fA-F]+|\b(?:evm|msg|tx|calldata|abi|memory)\.[a-zA-Z_]\w*|\b[a-zA-Z_]\w*|\b\d+/g;
  tokens.lastIndex = pos;
  let unclosed = false;
  for (let m; (m = tokens.exec(line));) {
    const cast = /^(?:bytes(?:[1-9]|[12]\d|3[0-2])|address|uint\d+)$/.test(m[0]) &&
      /^\s*\(/.test(line.slice(tokens.lastIndex));
    const kind = cast ? "prim" : tokenClass(m[0]);
    if (!kind) continue;
    if (node && pos < m.index) node.append(line.slice(pos, m.index));
    span(node, m[0], kind);
    pos = tokens.lastIndex;
    if (m[0].startsWith("/*") && !m[0].endsWith("*/")) unclosed = true;
  }
  if (node && pos < line.length) node.append(line.slice(pos));
  return unclosed;
}

// A list value can continue after its first ]: the shared overlay form is
// `[prefix] ++ (condition ? [tail] : [])`. Keep the whole expression together,
// including a line that closes one list and opens another at the same indent.
// Strings and comments do not contribute delimiters, and an enclosing line
// is never consumed when an expression is incomplete.
function listExpressionEnd(rows, start) {
  const indent = rows[start].length - rows[start].trimStart().length;
  const stack = [];
  const opening = new Map([[ ")", "(" ], [ "]", "[" ], [ "}", "{" ]]);
  let comment = false;
  for (let index = start; index < rows.length; index++) {
    const line = rows[index];
    if (index > start && line.trim() && line.length - line.trimStart().length < indent) return null;
    let offset = 0;
    if (comment) {
      const end = line.indexOf("*/");
      if (end < 0) continue;
      offset = end + 2;
      comment = false;
    }
    const tokens = /\/\/.*|\/\*.*?(?:\*\/|$)|"(?:\\.|[^"\\])*"?|[()[\]{}]/g;
    tokens.lastIndex = offset;
    for (let match; (match = tokens.exec(line));) {
      const token = match[0];
      if (token.startsWith("//")) break;
      if (token.startsWith("/*")) { comment = !token.endsWith("*/"); continue; }
      if (token.startsWith('"')) continue;
      if ("([{".includes(token)) stack.push(token);
      else if (stack.at(-1) === opening.get(token)) stack.pop();
      // A continuation heading may begin with the previous list's ], which
      // belongs to its parent. Other mismatches are left to the indent rule.
      else if (index !== start || stack.length) return null;
    }
    if (!stack.length) return index === start ? null : index;
  }
  return null;
}

// Each heading owns the more deeply indented lines that follow it. Include
// closing delimiters while leaving sibling statements available.
function foldRanges(rows) {
  const ends = new Map();
  const open = [];
  let previous = -1;
  let previousIndent = 0;
  for (const [index, line] of rows.entries()) {
    const content = line.trimStart();
    if (!content) continue;
    const indent = line.length - content.length;
    while (open.length && open.at(-1).indent >= indent) {
      const heading = open.pop();
      const head = rows[heading.index].trimEnd();
      const end = content.trimEnd();
      const closes = heading.indent === indent && ((/^\}\)?$/.test(end) && head.endsWith("{")) ||
        (head.endsWith("(") && /^\)(?:\s*\/\/.*)?$/.test(end)) ||
        (head.endsWith("[") && /^\],?(?:\s*\/\/.*)?$/.test(end)));
      ends.set(heading.index, closes ? index : previous);
    }
    if (previous >= 0 && previousIndent < indent) open.push({index: previous, indent: previousIndent});
    previous = index;
    previousIndent = indent;
  }
  for (const heading of open) ends.set(heading.index, previous);
  for (const heading of ends.keys()) {
    if (!rows[heading].trimEnd().endsWith("[")) continue;
    const end = listExpressionEnd(rows, heading);
    if (end !== null) ends.set(heading, end);
  }
  return ends;
}

function showListing() {
  syncTabs();
  if (!data) return;
  const id = ++renderVersion;
  $("symbol-help").hidden = true;
  inputOrigins = declaredInputs(data.listing[view]);
  const rows = data.listing[view].split("\n");
  const ends = foldRanges(rows);
  const folded = foldedByView.get(view) ?? new Set();
  foldedByView.set(view, folded);
  const details = $("byte-details");
  const detailHeads = view === "ssa" ? [] : [...ends.keys()].filter(index =>
    /^\s*\w+ = (?:layout_checks|overlay_slice|overlay_image|patch_window)\($/.test(rows[index]));
  details.hidden = detailHeads.length === 0;
  const detailSet = new Set(detailHeads);
  function syncDetailsButton() {
    const collapsed = detailHeads.length > 0 && detailHeads.every(index => folded.has(index));
    details.textContent = collapsed ? "展开布局细节" : "收起布局细节";
    details.setAttribute("aria-pressed", String(collapsed));
  }
  syncDetailsButton();
  const mounted = [];
  const hiddenRows = new Uint8Array(rows.length);
  const host = $("lines");
  const pane = $("listing");
  host.replaceChildren();
  pane.hidden = false;
  pane.scrollTo(0, 0);
  $("notice").hidden = true;
  $("line-count").textContent = numberFormat.format(rows.length) + " 行";
  $("copy").disabled = false;
  clearTimeout(copyTimer);
  $("copy").textContent = "复制代码";
  visibleChunks?.disconnect();
  let next = 0;
  let inComment = false;
  const starts = new WeakMap();

  function updateVisibility(first, last) {
    let hiddenThrough = first - 1;
    for (let i = first; i <= last; i++) {
      const hidden = i <= hiddenThrough;
      hiddenRows[i] = Number(hidden);
      const row = mounted[i];
      if (row && row.hidden !== hidden) row.hidden = hidden;
      if (!hidden && folded.has(i)) hiddenThrough = ends.get(i);
    }
  }
  if (folded.size) updateVisibility(0, rows.length - 1);

  function markFold(button, row, index) {
    const collapsed = folded.has(index);
    const label = (collapsed ? "展开" : "折叠") + "第 " + (index + 1) + " 行代码块";
    button.title = label;
    button.setAttribute("aria-label", label);
    button.setAttribute("aria-expanded", String(!collapsed));
    if (collapsed) row.dataset.folded = "… " + numberFormat.format(ends.get(index) - index) + " 行";
    else delete row.dataset.folded;
  }

  function toggleFold(event) {
    const button = event.currentTarget;
    const row = button.closest(".line");
    const index = Number(row.dataset.n) - 1;
    if (folded.has(index)) folded.delete(index);
    else folded.add(index);
    markFold(button, row, index);
    // Record visibility for the whole block, including chunks still to render.
    updateVisibility(index, ends.get(index));
    if (detailSet.has(index)) syncDetailsButton();
  }

  details.onclick = () => {
    const collapse = !detailHeads.every(index => folded.has(index));
    for (const index of detailHeads) {
      if (collapse) folded.add(index);
      else folded.delete(index);
      const row = mounted[index];
      const button = row?.querySelector(".fold");
      if (button) markFold(button, row, index);
    }
    updateVisibility(0, rows.length - 1);
    syncDetailsButton();
  };

  function highlight(chunk) {
    if (id !== renderVersion || !starts.has(chunk)) return;
    let comment = starts.get(chunk);
    starts.delete(chunk);
    for (const code of chunk.querySelectorAll("code")) {
      const fragment = document.createDocumentFragment();
      comment = paintLine(code.textContent, fragment, comment);
      code.replaceChildren(fragment);
    }
  }

  const observer = "IntersectionObserver" in window ? new IntersectionObserver((entries) => {
    for (const entry of entries) {
      if (entry.isIntersecting) { highlight(entry.target); observer.unobserve(entry.target); }
    }
  }, {root: pane, rootMargin: "500px 0px"}) : null;
  visibleChunks = observer;

  // Publish searchable text throughout the listing. Tokenize the first screen
  // immediately and the other chunks as they approach the viewport.
  function batch() {
    if (id !== renderVersion) return;
    const batchEnd = Math.min(next + 768, rows.length);
    const fragment = document.createDocumentFragment();
    while (next < batchEnd) {
      const chunk = document.createElement("div");
      const first = next;
      starts.set(chunk, inComment);
      const end = Math.min(next + 96, batchEnd);
      for (; next < end; next++) {
        const row = document.createElement("div");
        row.className = "line";
        row.dataset.n = String(next + 1);
        const gutter = document.createElement("span");
        gutter.className = "gutter";
        gutter.textContent = row.dataset.n;
        if (ends.has(next)) {
          const button = document.createElement("button");
          button.type = "button";
          button.className = "fold";
          markFold(button, row, next);
          button.addEventListener("click", toggleFold);
          gutter.append(button);
        }
        const code = document.createElement("code");
        code.textContent = rows[next];
        if (inComment || rows[next].includes("/*")) inComment = paintLine(rows[next], null, inComment);
        row.append(gutter, code);
        if (hiddenRows[next]) row.hidden = true;
        mounted.push(row);
        chunk.append(row);
      }
      fragment.append(chunk);
      if (first === 0 || !observer) highlight(chunk);
      else observer.observe(chunk);
    }
    host.append(fragment);
    if (next < rows.length) setTimeout(batch, 0);
    else $("editor").setAttribute("aria-busy", "false");
  }
  $("editor").setAttribute("aria-busy", "true");
  batch();
}

function readingMemoryCounts(source) {
  let loads = 0, stores = 0;
  const tokens = /"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\/\*[\s\S]*?(?:\*\/|$)|\/\/[^\n]*|\b(mload|mstore)\s*\(/g;
  for (const match of source.matchAll(tokens)) {
    if (match[1] === "mload") loads++;
    if (match[1] === "mstore") stores++;
  }
  return {loads, stores};
}

function showAnalysis(report, sourceOrder) {
  const fmt = (n) => numberFormat.format(n);
  const status = report?.status;
  const complete = status === "complete";
  let title = complete ? "内存值分析已完成" : "内存值分析未完成";
  let detail;
  if (complete) {
    detail = "已处理 " + fmt(report.processed) + " 个入口上下文。" +
      (report.loads ? "执行 IR 的 " + fmt(report.loads) + " 个 MLOAD 中，" + fmt(report.directLoads) + " 个可直接取值。" : "");
  } else if (status && status !== "not_run") {
    const pc = "PC " + report.pc;
    let reason;
    switch (status) {
      case "context_limit": reason = pc + " 达到 " + fmt(report.budget) + " 个入口上下文的预算"; break;
      case "stack_limit": reason = pc + " 的操作数深度为 " + fmt(report.height) + "，上限为 " + fmt(report.limit); break;
      case "target_limit": reason = pc + " 的跳转目标待定，代码中有 " + fmt(report.targets) + " 个合法目标，上限为 " + fmt(report.limit); break;
      case "argument_limit": reason = "块参数传播达到预算，仍有 " + fmt(report.remainingArguments) + " 项待处理"; break;
      case "template_mismatch": reason = pc + " 的可执行指令与源字节码不匹配"; break;
      case "certificate_rejected": reason = "路径或操作数证书校验未通过"; break;
      default: reason = "分析结果未经确认";
    }
    detail = reason + "。已完整处理 " + fmt(report.processed) + " 个入口上下文，使用带后备的内存读取。";
  } else {
    title = status === "not_run" ? "内存值分析未运行" : "内存值分析状态未知";
    detail = "";
  }
  $("analysis-status").textContent = "反编译已完成 · " + title;
  const remaining = readingMemoryCounts(sourceOrder);
  $("analysis-detail").textContent = detail + " 源顺序视图保留 " + fmt(remaining.loads) + " 个普通 mload、" +
    fmt(remaining.stores) + " 个普通 mstore。";
  $("analysis").dataset.status = complete ? "complete" : "incomplete";
  $("analysis").hidden = false;
}

async function lookup(raw, targetView, nav) {
  controller?.abort();
  const request = new AbortController();
  controller = request;
  view = views.has(targetView) ? targetView : "structured";
  syncTabs();
  const trimmed = raw.trim();
  input.value = trimmed;
  $("address-error").hidden = true;
  input.removeAttribute("aria-invalid");
  state("正在获取链上字节码并反编译…");
  if (!/^0x[\da-f]{40}$/i.test(trimmed)) {
    const message = "请输入以 0x 开头的 40 位十六进制地址。";
    input.setAttribute("aria-invalid", "true");
    $("address-error").textContent = message;
    $("address-error").hidden = false;
    $("notice").textContent = "等待有效的合约地址";
    $("editor").setAttribute("aria-busy", "false");
    input.focus();
    return;
  }
  address = trimmed;
  setUrl(nav);
  $("editor").setAttribute("aria-busy", "true");
  try {
    const response = await fetch("/api/decompile?address=" + encodeURIComponent(address) +
      "&context=" + encodeURIComponent(readingContext) +
      (memoryDetail === "contextual" ? "&detail=contextual" : ""), {signal: request.signal});
    const result = await response.json();
    if (controller !== request) return;
    if (!response.ok) throw new Error(result.error?.message || "服务暂时不可用，请重试。");
    data = result;
    $("result-meta").textContent = "区块 #" + numberFormat.format(BigInt(result.blockNumber)) +
      " · " + numberFormat.format(result.runtimeBytes) + " 字节";
    const short = result.address.slice(0, 8) + "…" + result.address.slice(-6);
    $("source-id").textContent = (names.get(result.address) || short) + " · " + result.model;
    const elapsed = result.analysisMs < 1000 ? result.analysisMs + " 毫秒" : (result.analysisMs / 1000).toFixed(2) + " 秒";
    $("analysis-time").textContent = "分析耗时 " + elapsed + (result.cacheHit ? "（缓存结果）" : "");
    $("meta-address").textContent = result.address;
    $("block-hash").textContent = result.blockHash;
    $("code-hash").textContent = result.listing.codeHash;
    $("provenance").hidden = false;
    showAnalysis(result.listing.memoryAnalysis, result.listing.sourceOrder);
    showListing();
  } catch (err) {
    if (controller !== request || request.signal.aborted) return;
    state(err instanceof TypeError ? "无法连接反编译服务，请重试。" : err.message);
    $("editor").setAttribute("aria-busy", "false");
  }
}

function selectView(tab) {
  view = tab.dataset.view;
  setUrl("pushState");
  showListing();
}

$("lookup").addEventListener("submit", (e) => {
  e.preventDefault();
  lookup(input.value, view, "pushState");
});
$("reading-context").addEventListener("change", () => {
  readingContext = $("reading-context").value;
  lookup(input.value, view, "pushState");
});
$("memory-detail").addEventListener("change", () => {
  memoryDetail = $("memory-detail").value;
  lookup(input.value, view, "pushState");
});
for (const example of examples) {
  example.addEventListener("click", () => lookup(example.dataset.address, "structured", "pushState"));
}
for (const [i, tab] of tabs.entries()) {
  tab.addEventListener("click", () => selectView(tab));
  tab.addEventListener("keydown", (e) => {
    const choices = {ArrowLeft: (i + tabs.length - 1) % tabs.length, ArrowRight: (i + 1) % tabs.length, Home: 0, End: tabs.length - 1};
    if (!Object.hasOwn(choices, e.key)) return;
    e.preventDefault();
    const next = tabs[choices[e.key]];
    next.focus();
    selectView(next);
  });
}

$("lines").addEventListener("click", (e) => {
  const token = e.target.closest(".reg[title], .prim[title]");
  const help = $("symbol-help");
  help.hidden = !token;
  if (token) help.textContent = token.textContent + " · " + token.title;
});
$("listing").addEventListener("keydown", (e) => {
  if (e.key === "Escape") $("symbol-help").hidden = true;
});

$("copy").addEventListener("click", async () => {
  if (!data) return;
  const version = renderVersion;
  const text = data.listing[view];
  let copied = false;
  try {
    if (navigator.clipboard) {
      await navigator.clipboard.writeText(text);
      copied = true;
    }
  } catch { /* Use native selection on LAN HTTP or when clipboard access is denied. */ }
  if (!copied) {
    const field = document.createElement("textarea");
    field.value = text;
    field.className = "sr-only";
    document.body.append(field);
    field.select();
    try { copied = document.execCommand("copy"); } catch { copied = false; }
    finally { field.remove(); $("copy").focus(); }
  }
  if (renderVersion !== version) return;
  $("copy").textContent = copied ? "已复制" : "复制失败";
  clearTimeout(copyTimer);
  copyTimer = setTimeout(() => { $("copy").textContent = "复制代码"; }, 1600);
});

function fromLocation() {
  const params = new URLSearchParams(location.search);
  const requested = params.get("address") ?? firstAddress;
  const targetView = params.get("view");
  readingContext = params.get("context") === "unrestricted" ? "unrestricted" : "evm64";
  $("reading-context").value = readingContext;
  memoryDetail = params.get("detail") === "contextual" ? "contextual" : "adaptive";
  $("memory-detail").value = memoryDetail;
  if (data && requested.toLowerCase() === data.address && data.listing.readingContext === readingContext &&
      data.listing.memoryDetail === memoryDetail) {
    input.value = requested;
    view = views.has(targetView) ? targetView : "structured";
    showListing();
  } else lookup(requested, targetView, null);
}
window.addEventListener("popstate", fromLocation);
fromLocation();
