From L3 Require lin3e224_class lin3e228_loop lin3e243_range lin3e255_depth lin3e259_index lin3e290_middle.
From L3 Require Import lin3e259_index lin3e224_class lin3e290_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e255_depth lin3e243_range.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room_contact : headroom 8 64 16 100.
Proof. unfold headroom,markerAt. vm_compute. lia. Qed.
Lemma full_window : window 5 625 154 (15+100).
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Lemma fits_seven depth : 7<=depth -> 3<=depth /\ 15<turns depth.
Proof.
 intro H. split;[lia|]. unfold turns.
 change (2^4<=2^(depth-3)). apply Nat.pow_le_mono_r;lia.
Qed.
Local Opaque lin3e251_deposit.front4 lin3e254_affine.shift4 lin3e137_cnt.cntA lin3e254_series.series4 lin3e227_relay.balanceAt.
