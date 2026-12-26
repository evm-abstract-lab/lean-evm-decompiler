// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Amounts {
    function scale(uint256 amount) external pure returns (uint256) {
        return amount * 1 ether;
    }
    function product(uint256 amount, uint256 rate) external pure returns (uint256) {
        return amount * rate;
    }
    function checked(bool enabled, uint256 amount) external pure returns (uint256) {
        return enabled ? amount * 7 : 0;
    }
    function normalize(uint256 amount) external pure returns (uint256, bool) {
        return (amount + 5, amount != 0);
    }
    function flags(bool flag) external pure returns (bool, bool) {
        return (flag, !flag);
    }
}
