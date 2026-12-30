// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;
contract LayoutFixture {
    struct Packet {
        address owner;
        uint8 tag;
        bytes data;
    }
    function inspect(Packet calldata p) external pure returns (address, uint8, bytes32) {
        return (p.owner, p.tag, keccak256(p.data));
    }
}
