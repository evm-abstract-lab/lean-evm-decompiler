// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Windows {
    struct Envelope {
        bytes payload;
        address owner;
    }
    function prefix(bytes calldata data) external pure returns (bytes32 first, bytes32 second) {
        require(data.length >= 64);
        assembly { first := calldataload(data.offset) second := calldataload(add(data.offset, 32)) }
    }
    function stringWord(string calldata text) external pure returns (bytes32 word) {
        require(bytes(text).length >= 64);
        assembly { word := calldataload(add(text.offset, 32)) }
    }
    function envelope(Envelope calldata item) external pure returns (address, bytes32) {
        return (item.owner, keccak256(item.payload));
    }
}
