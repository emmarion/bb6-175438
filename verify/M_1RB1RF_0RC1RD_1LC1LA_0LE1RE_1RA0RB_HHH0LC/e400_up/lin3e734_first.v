From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e42_fast lin3e437_six lin3e472_room lin3e554_source lin3e653_start lin3e671_law lin3e702_case lin3e719_back lin3e725_tag lin3e727_after lin3e727_object lin3e728_law lin3e730_pass lin3e734_early lin3e734_move lin3e734_pair lin3e734_room lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e223_place lin3e725_tag lin3e734_pair.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e727_object lin3e730_pass.
Local Open Scope nat_scope.
Local Opaque initialUpper horizonX.
From L3 Require Import lin3e221_loop lin3e671_law lin3e702_case lin3e719_back lin3e727_after lin3e734_early lin3e734_move.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e724_law.twoSize.
From L3 Require Import lin3e734_room lin3e728_law lin3e472_room.
Local Open Scope nat_scope.
Local Opaque afterTwo.
Definition afterSlots n q C :=
 overSlots (Pnx (upperP (level n))) (afterTwo n q C).
Theorem read_original n q C R c :
 let k:=level n in let P:=Pnx (upperP k) in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q -> horizonX k mod 4=0 ->
 scanning (S n) 10 false P (afterTwo n q C) (rowBase k R) c ->
 exists dst,c -[tm]->* dst /\ scanning (S n) 11 true (Pnx P) (afterSlots n q C) R dst.
Proof.
 intros k P K E A H M V.
 pose proof (old_enough _ K) as L. pose proof (plain_second k K) as T.
 exact (sweep_return (S n) (secondD k) (initialUpper k) (horizonX k) 10 (afterTwo n q C)
   R c ltac:(lia) M (proj1 (proj2 (proj1 (proj1 T))))
   (regA_PL k 2 ltac:(lia)) (proj1 (proj2 T)) (second_prices k K ltac:(lia) M)
   (slots_room n q C K E A H) V).
Qed.
Lemma size_original : Z.of_nat (afterSlots 3 3484 3391)=568015113%Z.
Proof.
 unfold afterSlots,overSlots. change (level 3) with 7.
 unfold PEof,upperP,Pnx,PK. pose proof two_swept_size. pose proof seven_level. lia.
Qed.
Local Opaque scanning rowBase lowerBand wideRoom afterSlots lin3e626_kind.suffix.
