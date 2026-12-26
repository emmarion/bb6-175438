From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop lin3e223_place lin3e38_fin lin3e42_fast lin3e34_tr lin3e227_room lin3e230_fire lin3e233_train lin3e233_pass lin3e233_mark lin3e233_middle lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem returned_large q p I b B a :
 let z:=z3 q p in let f:=(3+z)%nat in
 scales3 q p -> middle q I -> Z.of_nat b<=Z.of_nat B+p4 p ->
 Z.of_N a=5+Z.of_nat B+(-32*train3 p I-48+128*p4 z-Z.of_nat b)+
    lin3e190_merge.bias [] f tE ->
 p4 f<=4*Z.of_N (a-2).
Proof.
 intros z f H M D E.
 pose proof (proj2 (proj2 (train3_range _ _ _ H M))) as R. fold z in R.
 pose proof (proj2 (end3_price _ _ H)) as K. fold z in K.
 assert (F:5<=Z.of_nat z) by (unfold z,z3;destruct H;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 assert (Y:p4 f=64*p4 z).
 { change (p4 (S (S (S z)))=64*p4 z). rewrite !fourS. lia. }
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 rewrite G in E. assert (A:Z.of_nat f=3+Z.of_nat z) by (unfold f;lia).
 lia.
Qed.
Theorem enough_B0 n a :
 let ka:=level n in let P:=upperP ka in
 p4 (3+z3 (third ka) (span3 n))<=4*Z.of_N (a-2) ->
 B0of P (M2K ka)<=Z.of_N (a-2).
Proof.
 intros ka P H. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - pose proof (lvk2_K _ K) as F. fold (upperP ka) in F. fold P in F.
   destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & B & _). lia.
 - pose proof (compare_p4 (S (S (S (S (S (S (S (P+P))))))))
     (3+z3 (third ka) (span3 n)) ltac:(unfold z3,third,Pnx;fold P;lia)) as A.
   rewrite !fourS,p4plus in A. lia.
Qed.
