From L3 Require lin3e221_loop lin3e41_fin lin3h22_values lin3h32_rows lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3e242_fall.rest4 lin3e242_fall.credit4.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Hypothesis K : 9<=ka<=17.
Variables kc jc kk:nat.
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Definition rectLaw (U Kk:nat) : Prop := lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) xf U Kk.
End Link.
