From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e17_abs lin3e503_price lin3e522_exact lin3e15_psi lin3e15_ucls lin3e39_ncfz lin3e537_digit.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma one_value u : NF u -> Ev (u++[pB])=Z.of_N (Tv (u++[pB])).
Proof. intro F. apply Ev_NF. apply NF_app. split;[exact F|repeat constructor]. Qed.
Lemma one_word P Y :
 (0<=Y<2*4^Z.of_nat (S P))%Z -> Z.to_N Y mod 16=8 ->
 exists hb:bool, (Z.of_N (Tv (lowW (Z.to_N Y) P))+
   (if hb then 4^Z.of_nat (S P) else 0)=Y)%Z.
Proof.
 intros B R. set (y:=Z.to_N Y) in *.
 assert (M:y mod 4=0).
 { pose proof (N.div_mod y 16 ltac:(lia)). symmetry.
   apply (N.mod_unique _ _ (4*(y/16)+2));lia. }
 pose proof (Tv_lowW y P) as T. rewrite M,N.add_0_r in T. rewrite T.
 set (a:=4^N.of_nat (S P)).
 assert (A:Z.of_N a=(4^Z.of_nat (S P))%Z) by (unfold a;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 assert (E:Z.of_N y=Y) by (unfold y;rewrite Z2N.id by lia;reflexivity).
 destruct (N.lt_ge_cases y a) as [L|L].
 - exists false. rewrite N.mod_small by lia. lia.
 - exists true. replace (y mod a) with (y-a);[lia|apply (N.mod_unique _ _ 1);lia].
Qed.
Theorem single_iff P r : (1<=P)%nat ->
 (LandG ucb3 P r <-> single_land P r).
Proof.
 intro H. unfold single_land. cbv zeta.
 split.
 - intros (u & hb & A & B & F & L & I & O & E).
   change (9*N.of_nat P+108+3<=r) in B.
   change (length (u++[pB])=P) in L.
   change (okG (u++[pB])) in I.
   change (Ev (u++[pB])+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z in E.
   rewrite one_value in E by exact F.
   assert (Nf:NF (u++[pB])) by (apply NF_app;split;[exact F|repeat constructor]).
   destruct (recover_word P _ _ hb Nf L E) as (C & M & D).
   destruct (one_join _ _ _ H M D) as [R W].
   rewrite W in I. split;[exact A|]. split;[lia|]. exact (conj C (conj R (proj1 (one_price _ _) I))).
 - intros (A & B & C & R & V).
   set (y:=Z.to_N (Y1 P r)) in *. set (u:=above_base y 1 (P-1)).
   pose proof (one_split y P H R) as E. fold u in E.
   assert (F:NF u) by (apply (NF_app_inv _ [pB]);rewrite <-E;apply NF_lowW).
   pose proof (proj2 (one_price _ _) V) as I. fold u in I.
   destruct (one_word _ _ C R) as [hb J]. fold y in J. rewrite E in J.
   exists u,hb. refine (conj A (conj _ (conj F (conj _ (conj I (conj (one_out _ _ I) _)))))).
   + change (9*N.of_nat P+108+3<=r). lia.
   + change (length (u++[pB])=P). rewrite <-E. apply lowW_length.
   + change (Ev (u++[pB])+(if hb then 4^Z.of_nat (S P) else 0)=Y1 P r)%Z.
     rewrite one_value by exact F. exact J.
Qed.
