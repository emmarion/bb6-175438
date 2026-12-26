From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_room lin3e227_start lin3e255_tick lin3e288_class lin3e34_tr lin3e38_fin lin3e42_fast lin3e476_step lin3e505_step lin3e512_turn lin3e514_link lin3e514_place lin3e514_refresh lin3e525_depth lin3e525_plan lin3e527_four lin3e528_scale lin3e532_entry lin3e540_blocks lin3e540_entry lin3e540_touch lin3e543_form lin3e548_count lin3e549_bounds lin3e550_scale lin3e558_chain lin3e559_bill lin3e559_entry lin3e559_prefix lin3e559_return lin3e560_gap lin3e595_bills lin3e595_birth lin3e595_return lin3e595_start lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e288_class.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e38_fin lin3e223_place lin3e525_plan lin3e549_bounds lin3e548_count lin3e550_scale lin3e505_step lin3e540_blocks lin3e540_entry lin3e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start lin3e543_form.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_blocks.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e532_entry lin3e543_form lin3e476_step lin3e34_tr lin3e227_room lin3e558_chain lin3e525_depth lin3e514_refresh lin3e514_link lin3e514_place lin3e512_turn lin3e527_four lin3e528_scale lin3e221_loop lin3e525_plan lin3e559_bill lin3e559_return lin3e595_bills lin3e559_prefix lin3e559_entry lin3e560_gap lin3e595_birth lin3e595_return lin3e595_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma regular_bank k v :
 7<=k -> loaded k v -> fundsAt k 4 (refreshed 2 v).
Proof.
 intros K L. pose proof (proj2 (regular_load k v ltac:(lia) L)) as B.
 change (B0of (upperP k) (M2K k)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL k 1 ltac:(lia)).
 - exact (max_width _ (root_ok k 0 0 0 ltac:(lia))).
 - lia.
Qed.
Theorem regular_prefix k j :
 7<=k -> openingFour k j -> loaded k (firstToken k j) ->
 exists z, byCall k j 0 false (jump_at k) z /\ tl z=firstAbove k j.
Proof.
 intros K O L. set (v:=firstToken k j) in *.
 set (t:=lastRow k 4 (refund k 2)).
 assert (C:calls k 4 7 (refreshed 2 v) [] t [placed k 2 v]).
 { exact (append_calls k 4 3 4 _ _ _ _ _ _
    (priced_birth k 2 v K (safe_small k 7 ltac:(lia) ltac:(lia)) L)
    (three_calls k 4 (refund k 2) [placed k 2 v])). }
 destruct (priced_bills k 4 7 (refreshed 2 v) [] t [placed k 2 v] ltac:(lia) (safe_small k 11 ltac:(lia) ltac:(lia))
   (conj eq_refl eq_refl) (regular_bank k v K L) C) as (T & _).
 exists (line k 11 t [placed k 2 v]). split;[|reflexivity].
 unfold byCall. rewrite (after_short k j ltac:(lia) O).
 exact (regular_schedule _ _ _ _ _ T false (jump_at k)).
Qed.
Lemma priced_visits n Fb i j q a p z c :
 let k:=level n in 6<=k -> p+3<=i -> 1<=q ->
 schedule k 0 q true (firstHeight k) (zStart k j) a p z ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i q a p z dst.
Proof.
 intros k K B H T F. destruct q as [|q];[lia|].
 pose proof (proj2 (reserve_for_room n q j a p z ltac:(fold k;lia) T)) as R.
 exact (funded_blocks (S q) H n Fb i 0 true (firstHeight k) (zStart k j) a p z c
   (earlier_room n (0+S q-1) (S q) ltac:(lia) R) B T F).
Qed.
Lemma priced_call n Fb i j u a p z c :
 let k:=level n in 6<=k -> p+3<=i -> openingFour k j ->
 byCall k j u a p z ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i (callDate u) a p z dst.
Proof.
 intros k K B O T F. unfold byCall in T. unfold openingFour in O.
 pose proof (concat_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ O T) as D.
 replace (4+(callDate u-4)) with (callDate u) in D by (unfold callDate;lia).
 exact (priced_visits n Fb i j (callDate u) a p z c K B ltac:(unfold callDate;lia) D F).
Qed.
Theorem regular_handoff n i src :
 let k:=level n in 7<=k -> entryAt n i src ->
 exists j, strongPrice (jump_at k) (firstToken k j) /\ atHandoff n i src j /\ runsCalls n i src j.
Proof.
 intros k K A.
 destruct (priced_start n i src ltac:(fold k;lia) A) as (j & c & Seed & P & F).
 destruct A as (bare & q & gd & (_ & _ & G) & Id & _).
 fold k in G. assert (B:jump_at k+3<=i) by (clear - G Id;lia).
 pose proof (regular_priced n _ i j c K B Seed F) as Y0.
 pose proof (proj1 Y0) as L.
 assert (O:openingFour k j) by exact (regular_opening n j K Seed).
 destruct (regular_prefix k j K O L) as (z & T & E).
 destruct (priced_call n _ i j 0 false (jump_at k) z c ltac:(lia) B O T F) as (dst & R & S0).
 exists j. split;[exact Y0|]. split.
 2:{ intros u b e y H V.
     destruct (priced_call n _ i j u b e y c ltac:(lia) H O V F) as (d & X & Y).
     exists d. exact (conj (progress_trans _ _ _ _ P X) Y). }
 split;[exact (conj (proj1 Seed) (fun _=>Seed))|]. split;[exact L|]. split;[exact O|].
 exists z. split;[exact T|]. split;[exact E|]. exists dst.
 exact (conj (progress_trans _ _ _ _ P R) S0).
Qed.
