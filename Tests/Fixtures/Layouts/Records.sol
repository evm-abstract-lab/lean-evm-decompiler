// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Records {
    struct Row {
        address owner;
        uint8 tag;
        uint128 limit;
        bytes32 note;
        bool active;
    }

    function first(Row[] calldata rows) external pure returns (address, uint8, uint128, bytes32, bool) {
        Row calldata item = rows[0];
        return (item.owner, item.tag, item.limit, item.note, item.active);
    }

    function at(Row[] calldata rows, uint256 index) external pure returns (address, uint128) {
        Row calldata item = rows[index];
        return (item.owner, item.limit);
    }

    function choose(address who, uint256 amount, bool enabled) external pure returns (uint256) {
        return who != address(0) && enabled ? amount : 0;
    }

    function valueOrOne(uint256 amount) external pure returns (uint256) {
        return amount == 0 ? 1 : amount;
    }
}
