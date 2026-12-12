// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;
contract ArrayFixture {
    function pick(address[] calldata accounts, uint256 index) external pure returns (address) {
        return accounts[index];
    }
    function digest(bytes calldata payload) external pure returns (bytes32) {
        return keccak256(payload);
    }
    function independent(uint256 a, uint256 b) external pure returns (uint256) {
        return a ^ b;
    }
}
