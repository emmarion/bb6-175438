From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e17_abs lin3e15_psi lin3e17_val lin3e17_valb lin3e0_fastphi lin3e503_train lin3e28_merge lin3e503_mass lin3e27_merge.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition full_merge p s G :=
 let q:=S p in let L:=LpN q in let hb:=L <? s in
 let rho:=if hb then s-L-1 else s-1 in
 1<=rho<L /\ 6<=G /\ train_number p q hb
   (Z.of_N (bOf q s)+Cw q hb-Z.of_N (G-2))%Z.
Theorem merge_exact p s n G :
 (4<=p)%nat ->
 ((exists pe rho m,mergeB (S p) s n G (dtsN p)=Some (pe,rho,m)) <-> full_merge p s G).
Proof.
 intro P. unfold full_merge,mergeB. cbv zeta. rewrite LpF_eq,blkFast_eq.
 set (q:=S p). set (L:=LpN q). set (hb:=L <? s).
 set (r:=if hb then s-L-1 else s-1). set (w:=blkN q r).
 assert (B:(2<=q)%nat) by (unfold q;lia).
 destruct ((2<=?q)%nat && (1<=?r) && (r<?L))%bool eqn:C.
 2:{ split;[intros (a & b & c & H);discriminate|intros ([I J] & _)].
     rewrite (proj2 (Nat.leb_le _ _) B),(proj2 (N.leb_le _ _) I),(proj2 (N.ltb_lt _ _) J) in C.
     discriminate. }
 rewrite !andb_true_iff,N.leb_le,N.ltb_lt in C. destruct C as ((_ & I) & J).
 assert (V:Ev w=(Z.of_N (bOf q s)+Cw q hb)%Z).
 { pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 I J ltac:(lia)) as A.
   fold L hb r w in A. rewrite A. ring. }
 rewrite <-V, <-(train_iff p ltac:(lia) q hb (Ev w) w G B).
 split.
 - intros (a & b & c & E). split;[lia|].
   destruct (absF _ _ _ _ _) as [[v g]|] eqn:A;[|discriminate].
   destruct (splitB _) as [u|] eqn:D;[|discriminate].
   destruct (okGS _) as [[l t]|] eqn:F;[|discriminate].
   destruct (_ && _)%bool eqn:U;[|discriminate].
   apply andb_true_iff in U as [U _]. apply N.eqb_eq in U. subst g.
   exists v. split;[reflexivity|]. exists u. rewrite F. auto.
 - intros (_ & v & A & u & D & F).
   rewrite A,D. destruct (okGS _) as [[l t]|];[|discriminate].
   rewrite (proj2 (N.leb_le _ _) (enough_cells p w (Ev w) n G v 2 P A)).
   do 3 eexists. reflexivity.
Qed.
