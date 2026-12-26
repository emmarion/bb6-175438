From L3 Require lin3e15_inst lin3e15_psi lin3e15_ucls lin3e503_price lin3e516_unit lin3e522_exact lin3e522_four lin3e9_unit lin3k_phi lin3r20_jumpc lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e15_ucls lin3e15_inst.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e15_psi lin3e15_ucls lin3e503_price lin3e516_unit lin3e522_four lin3e522_exact.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Theorem upper_land_iff P r : (4<=P)%nat ->
 (LandG (ucz3 lin3k_phi.pA) P r <-> upper_land P r).
Proof.
 intro H. unfold upper_land. cbv zeta.
 split.
 - intros (u & hb & A & B & F & L & I & O & E).
   change (9*N.of_nat P+108+3<=r) in B.
   change (length (u++base3)=P) in L.
   change (okG (u++base3)) in I.
   change (Ev (u++base3)+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z in E.
   rewrite four_value in E by exact F.
   assert (Nf:NF (u++base3)) by (apply NF_app;split;[exact F|repeat constructor]).
   destruct (recover_word P _ _ hb Nf L E) as (C & M & D).
   destruct (four_join _ _ _ H M D) as [R W].
   rewrite W in I. split;[exact A|]. split;[lia|]. exact (conj C (conj R (proj1 (base_price _ _) I))).
 - intros (A & B & C & R & V).
   set (y:=Z.to_N (Y1 P r)) in *. set (u:=above_base y 4 (P-4)).
   pose proof (four_split y P H R) as E. fold u in E.
   assert (F:NF u) by (apply (NF_app_inv _ base3);rewrite <-E;apply NF_lowW).
   pose proof (proj2 (base_price _ _) V) as I. fold u in I.
   destruct (make_word _ _ C R) as [hb J]. fold y in J. rewrite E in J.
   exists u,hb. refine (conj A (conj _ (conj F (conj _ (conj I (conj (four_out _ F I) _)))))).
   + change (9*N.of_nat P+108+3<=r). lia.
   + change (length (u++base3)=P). rewrite <-E. apply lowW_length.
   + change (Ev (u++base3)+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z.
     rewrite four_value by exact F. exact J.
Qed.
