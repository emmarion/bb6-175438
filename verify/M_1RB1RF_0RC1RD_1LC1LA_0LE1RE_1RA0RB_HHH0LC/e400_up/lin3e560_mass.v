From L3 Require lin3e203_ret lin3e20_zone lin3e230_cost lin3e233_mark lin3e257_gate lin3e276_stop lin3e288_class lin3e292_price lin3e297_weight lin3e366_train lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_child lin3e526_stop lin3e529_amount lin3e529_rows lin3e536_limit lin3e552_max lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_cost lin3e42_fast lin3e525_tick lin3e288_class lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e526_child lin3e526_stop lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token outR.
From L3 Require Import lin3e552_max lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e233_mark lin3e366_train lin3e529_rows lin3e536_limit lin3e297_weight lin3e292_price lin3e529_amount lin3e203_ret lin3e276_stop lin3e552_max lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma stop_weight d r rs G g gf :
 let P:=dP d in let x:=outR d r (length rs) in
 RegA P -> charged d r rs G g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R ((B & _ & E) & _ & (A & _) & T) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (lastPaid (dP d) r rs<=dM d) in U. rewrite E in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 set (L:=Z.to_N (thirdGap P gf)).
 assert (W:2*Z.of_N L<p4 (S (Pnx P))) by (unfold L,P;rewrite Z2N.id by exact T;exact H).
 pose proof (weight_limit P x g L R Y A W) as F.
 unfold lin3e292_price.weight in F. unfold stopMass,difference. fold L.
 rewrite Z.sub_sub_distr. exact F.
Qed.
Lemma last_cap d r row e :
 let P:=dP d in let q:=S (Pnx P) in let z:=sizeD q (e-2) in
 let pr:=quote [d] [row] r e in
 RegA P -> stops d [] row [] r -> scales3 q (e-2) -> snd pr<=power z ->
 fst pr<=80*p4 z.
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros P q z pr R [C [_ H]] Scale Bill.
 exact (token_ceiling q (e-2) (stopValue P (outR d r (length rs)) g gf)
  _ Scale (stop_weight _ _ _ _ _ _ R C H) Bill).
Qed.
