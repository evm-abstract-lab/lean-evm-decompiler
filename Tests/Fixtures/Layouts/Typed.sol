// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Typed {
    function decode(int8 a, int24 tick, int128 amount, int160 z, bytes4 tag, bytes20 account)
        external pure returns (int8, int24, int128, int160, bytes4, bytes20)
    {
        return (a, tick, amount, z, tag, account);
    }
    function indexedValues(int24[] calldata ticks, bytes4[] calldata tags, uint256 i)
        external pure returns (int24, bytes4)
    {
        return (ticks[i], tags[i]);
    }
    function extract(uint256 x) external pure returns (bytes4, uint256) {
        return (bytes4(bytes32(x)), x);
    }
    function uncheckedNarrow(uint256 x) external pure returns (int24) {
        return int24(uint24(x));
    }
    function wide(int256 x, bytes32 y) external pure returns (int256, bytes32) {
        return (x,y);
    }
}
