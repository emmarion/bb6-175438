From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e39_sz lin3e42_fast lin3e472_room lin3e548_cut lin3e557_fields lin3e668_law lin3e702_case lin3e719_back lin3e720_law lin3e720_second lin3e722_law lin3e722_price lin3e722_read lin3e722_room lin3e723_intro lin3e723_law lin3e723_train lin3e724_origin lin3e724_save lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e39_sz lin3e42_fast lin3e223_place lin3e722_price lin3e723_intro.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4.
From L3 Require Import lin3e548_cut lin3e557_fields lin3e668_law lin3e720_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 lin3e38_k2.kap2K lin3e504_hist.due lin3e505_pay.exitPay lin3e257_div.token lin3e271_full.train_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e472_room lin3e702_case lin3e719_back lin3e720_second lin3e722_room lin3e722_read lin3e722_law lin3e723_train lin3e723_law lin3e724_origin lin3e724_save.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate secondTail.
Theorem merge_price k C :
 let g:=merged k (S (finalCall C)) in let P:=upperP k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 priceB P g /\ residueB P g=3.
Proof.
 intros g P K F L H.
 destruct (three_prices k C K F L H) as (A & B & _).
 destruct (last_dates C L H) as [D E]. unfold rootAge in E.
 unfold g,merged. apply saved_price.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold P,upperP,Pnx. lia.
 - exact A.
 - exact B.
 - apply (return_price k C _ K F). lia.
Qed.
Definition twoSize n q := slotSize n q+PEof (upperP (level n)).
Definition atSecond n q C B dst :=
 let k:=level n in pastFrozen (S n) (upperP k) (twoSize n q) 3 (secondTail k C B) dst.
Theorem second_arrival n q C B c :
 let k:=level n in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lowerBand k q -> wideRoom k q ->
 atFrozen (S n) (upperP k) (slotSize n q) (frozenRear k C B) c ->
 exists dst,c -[tm]->* dst /\ atSecond n q C B dst.
Proof.
 intros k K F L H T W G.
 destruct (merge_price k C K F L H) as [Price Digit].
 destruct (slot_space n q K T W) as (J & U & _ & S0).
 fold k in U,S0.
 assert (A:wideEnough (upperP k) (slotSize n q)).
 { apply wider;[unfold slotSize;fold k;lia|exact J|unfold slotSize;fold k;lia]. }
 destruct (read_frozen (S n) (upperP k) (slotSize n q) (merged k (S (finalCall C))) (secondTail k C B) c (chPL k 1 ltac:(lia)) A Price G)
    as (dst & Run & End).
 rewrite Digit in End. exists dst. exact (conj Run End).
Qed.
Lemma size_second_seven : Z.of_nat (twoSize 3 3484)=535858702%Z.
Proof.
 unfold twoSize. change (level 3) with 7. unfold PEof,upperP,Pnx,PK.
 pose proof size_slot_seven. pose proof seven_level. lia.
Qed.
