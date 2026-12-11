"""Check the textual counting boundary; Lean content theorems do not cover it."""

import importlib.util
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location(
    "bench_memory_reading", Path(__file__).with_name("bench_memory_reading.py"))
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)


class ReadingMetrics(unittest.TestCase):
    def test_indexed_access_and_guarded_calldata_remain_physical(self):
        text = """
          v1 = word_array_at(base)[i]
          word_array_at(base)[i] = v1
          v2 = words32(region1_0_0, byte_length=64)[i]
          v3 = evm.staticcall(gas=1, target=2, input_data=abi.match_static(memory[p, length=n], selector=0x12345678, words=0, otherwise=original))
          v4 = evm.call(gas=1, target=2, input_data=abi.encodeWithSelector(0x12345678, v1))
        """
        result = bench.visible_metrics(text)
        self.assertEqual((result["indexed_physical_reads"], result["indexed_physical_writes"]), (1, 1))
        self.assertEqual(result["immutable_region_word_reads"], 1)
        self.assertEqual((result["static_abi_frames"], result["guarded_abi_frames"], result["call_raw_input"]), (1, 1, 1))

    def test_symbolic_error_is_separate_from_an_exact_or_matched_revert(self):
        metrics = bench.visible_metrics('revert_bytes(abi.errorFrame("mstore(", background=memory))\n'
                                       'revert Error("x")\nrevert_bytes(match_bytes(memory[p, length=n]))\n'
                                       'revert_bytes(concat(slice(abi.encodeWithSignature("Error(string)", "y"), 0, 69), tail))')
        self.assertEqual(metrics["encoded_prefix_reverts"], 1)
        self.assertEqual((metrics["symbolic_error_frames"], metrics["matched_revert_windows"],
                          metrics["decoded_revert_strings"], metrics["mstore"]), (1, 1, 1, 0))

    def test_packed_allocation_counts_distinguish_proved_and_alias_aware_inputs(self):
        metrics = bench.visible_metrics("packed1 = memory.allocatePacked(at=128, data=abi.encodePacked(x))\n"
                                       "packed2 = memory.packWords(base=p, fields=[x])\nv3 = keccak256(packed2.data)")
        self.assertEqual((metrics["packed_allocations"], metrics["packed_word_allocations"],
                          metrics["packed_hash_inputs"], metrics["raw_hash"]), (1, 1, 1, 0))

    def test_raw_call_input_notation_is_comparable(self):
        old = bench.visible_metrics("""
            ok = evm.call(gas=g, target=t, value=0,
                input_offset=add256(p, f(1, 2)), input_size=n,
                output_offset=q, output_size=32)
        """)
        new = bench.visible_metrics("""
            (ok, returndata17) = evm.call(gas=g, target=t, value=0,
                input_data=memory[add256(p, f(1, 2)), length=n],
                output_offset=q, output_size=32)
        """)
        self.assertEqual((old["call_raw_input"], new["call_raw_input"]), (1, 1))
        self.assertEqual((old["memory_windows"], new["memory_windows"]), (0, 1))
        self.assertEqual((old["call_legacy_raw_input"], new["call_legacy_raw_input"]), (1, 0))
        self.assertEqual(new["call_input_data_memory_windows"], 1)
        self.assertEqual(new["returndata_tuple_bindings"], 1)
        self.assertEqual(new["call_output_sizes"], 1)

    def test_zero_length_notation_does_not_imply_recovered_bytes(self):
        old = bench.visible_metrics("evm.call(input_offset=p, input_size=0x000)")
        new = bench.visible_metrics("evm.call(input_data=empty)")
        self.assertEqual(old["call_raw_input"], old["call_legacy_zero_input"])
        self.assertEqual(new["call_input_data_empty"], 1)
        self.assertEqual(new["call_raw_input"], 0)
        symbolic = bench.visible_metrics("evm.call(input_offset=p, input_size=sub(n, n))")
        self.assertEqual(symbolic["call_legacy_zero_input"], 0)

    def test_nested_alternatives_and_call_families(self):
        metrics = bench.visible_metrics("""
            evm.staticcall(gas=g, target=t,
                input_data=(c ? memory[p, length=n] : memory[q, length=m]))
            evm.delegatecall(gas=g, target=t, input_data=concat(a, slice(b, 1, n)))
            evm.callcode(gas=g, target=t, value=0, input_data=empty)
            evm.calldataload(0)
        """)
        self.assertEqual(metrics["calls"], 3)
        self.assertEqual(metrics["call_input_data"], 3)
        self.assertEqual(metrics["call_input_data_memory"], 1)
        self.assertEqual(metrics["call_input_data_memory_windows"], 2)
        self.assertEqual(metrics["call_raw_input"], 1)
        self.assertEqual(metrics["call_input_data_without_memory"], 2)
        self.assertEqual(metrics["call_input_unclassified"], 0)

    def test_annotations_do_not_create_operations(self):
        metrics = bench.visible_metrics('''
            // evm.call(input_offset=p, input_size=n); mload(p)
            /* mstore(p, v); memory[p, length=n] */
            annotation("evm.call(input_data=memory[p, length=1])", 'mstore8(p, 0)')
            bytes9 = be32(mload(p))
            mstore(p, decode32(bytes9))
            mstore8(q, 0)
        ''')
        self.assertEqual(metrics["calls"], 0)
        self.assertEqual(metrics["memory_windows"], 0)
        self.assertEqual((metrics["mload"], metrics["mstore"], metrics["mstore8"]), (1, 1, 1))

    def test_malformed_calls_are_not_silently_counted(self):
        for text in ("evm.call(input_data=memory[p, length=n)",
                     "evm.call(input_data=empty, input_data=empty)"):
            with self.assertRaises(ValueError):
                bench.visible_metrics(text)
        metrics = bench.visible_metrics("evm.call(g, t, v, p, n, q, m)")
        self.assertEqual(metrics["call_input_unclassified"], 1)
        self.assertEqual(metrics["call_raw_input"], 0)


if __name__ == "__main__":
    unittest.main()
