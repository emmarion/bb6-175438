From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e197_dash.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e17_any lin3e15_psi lin3s7_blk lin3e107_cfold lin3e190_merge lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e209_supply lin3e213_pair lin3e215_cut lin3e203_parent lin3e201_apply lin3e216_five lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma front_block q j h d :
 (LpN q+1<j<=maxSN (FO q tE))%N ->
 offset (FO q tE) j h=oddU q d ->
 exists W, Rep (KE,[0],q,oddValue q d) W (N.of_nat h) /\
 cl KE [0] W=cellsFN (FO q tE) j /\
 forall l n r, scene (FO q tE) j l n h r=cfgK KE [0] W l n ([S0]^^h *> r).
Proof.
 intros (J & T) E. change (j<=2*LpN q)%N in T.
 set (i:=(j-(LpN q+1))%N). set (W:=blkN q i).
 assert (B:(i<LpN q)%N) by (unfold i;lia).
 assert (L:length W=q) by apply blkN_length.
 assert (X:idx W=i) by (unfold idx,W; rewrite valW_blkN by exact B;lia).
 assert (D:degree [0] q W=j).
 { change (idx W+(LpN q+1)=j)%N. unfold i in X. lia. }
 destruct (identify [0] q tE W eq_refl (blk_okG _ _ B) L
      ltac:(unfold i in X;lia) (or_introl eq_refl)) as (_ & _ & C & P).
 rewrite D in C,P. change (normal [0] q tE) with (FO q tE) in C,P.
 exists W. split.
 - split;[intro Y;rewrite Y in L;cbn in L;subst q;change (LpN 0) with 1%N in *;lia|].
   split;[exact L|]. split;[reflexivity|].
   unfold Eh,oddValue. unfold offset in E. change (hv [0]) with 0%Z. lia.
 - split.
   + unfold cellsFN. rewrite C. reflexivity.
   + intros l n r. unfold scene. rewrite C. reflexivity.
Qed.
Lemma marker0 q p d :
 reserve q (S p) d -> (bres (value q d)=2 \/ 16*q+24<=gap p) ->
 vmk (KE,[0],q,value q d) (6*lin3e0_fastphi.LpF p) =
 Some (KE,[0],S q,value (S q) (advance q p d)).
Proof.
 intros (Q & A) G. pose proof (four_pos (S p)).
 unfold vmk,lval. change (hv [0]) with 0%Z. rewrite next_value,sixLz,<-p4_eq.
 pose proof (gapZ p). destruct (bres_spec (value q d)) as (u & D & T).
 destruct (bres (value q d)) as [|[|[|[|t]]]];try lia;
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;
 cbn [andb];f_equal;f_equal;ring.
Qed.
Definition tollOK q p I := bres I=2 \/ 16*q+24<=gap (p-1).
Lemma train0 p : forall q d, reserve q p d -> tollOK q p (value q d) ->
 vtrain (KE,[0],q,value q d) (dtsN p) =
 Some (KE,[0],p+q,trv p (value q d)) /\
 bres (trv p (value q d))=2 /\
 (p4 0+16*Z.of_nat (p+q)+24<=trv p (value q d))%Z.
Proof.
 induction p as [|p IH];intros q d H R.
 - destruct R as [R|R];[|change (16*q+24<=6) in R;lia].
   cbn [dtsN vtrain trv Nat.add]. exact (conj eq_refl (conj R (proj2 H))).
 - specialize (IH _ _ (reserve_step q p d H) (or_introl (next_residue q p d))).
   rewrite next_value,p4_eq in IH. replace (S p+q) with (p+S q) by lia.
   unfold tollOK in R. replace (S p-1) with p in R by lia.
   rewrite dtsN_S. cbn [vtrain trv]. rewrite (marker0 q p d H R),next_value,p4_eq.
   exact IH.
Qed.
Definition tail0 q p d B l r c :=
 let V:=trv p (oddValue q d) in let z:=p+q in
 bres V=2 /\ (p4 0+16*Z.of_nat z+24<=V)%Z /\
 exists X n, length X=z /\ Ew X=(V+2)%Z /\
  n+cl KE [0] X+2=B+trainMass p /\
  c=cfgK KE [0] X l n ([S0]^^2 *> r).
Theorem older_train q p d B l r c :
 PairInvO q p d B l r c -> tollOK q p (oddValue q d) ->
 exists c', c -[tm]->* c' /\ tail0 q p d B l r c'.
Proof.
 intros (((J & E & _) & M & _) & H & D & A & ->) G.
 set (F:=FO q tE) in *. set (U:=oddU q d) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (n:=B-(cellsFN F j+h)) in *.
 destruct (front_block q j h d (conj H J) E) as (W & RX & C & Q).
 assert (L:1<=q).
 { change (j<=2*LpN q)%N in J. destruct q;[change (LpN 0) with 1%N in J,H;lia|lia]. }
 set (a:=(oddValue q d-lin3e213_contact.base q)%Z).
 assert (Y:value q a=oddValue q d) by (unfold value,a;ring).
 assert (T:reserve q p a) by (split;[exact L|rewrite Y;exact A]).
 rewrite <-Y in G.
 destruct (train0 p q a T G) as (P & R & K).
 rewrite Y in P,R,K.
 destruct (vtrainC_ok _ _ _ P _ _ RX l n r) as
   (W1 & G1 & n1 & M1 & P1 & L1).
 set (V:=trv p (oddValue q d)) in *.
 assert (I:(lval [0%nat] (p+q) V=V+2)%Z).
 { unfold lval. rewrite R. change (hv [0]) with 0%Z. lia. }
 destruct (landingC _ _ _ _ _ _ M1 ltac:(pose proof (four_pos 0);lia))
   as (X & _ & LX & _ & EX & Reach).
 destruct (Reach l n1 r) as (n2 & P2 & L2).
 rewrite R in P2,L2. rewrite I in EX.
 cbn [clS] in L1. rewrite C,Nat2N.id in L1.
 unfold mass in M. rewrite dts_dtsN,Nat2N.id in P1.
 unfold boundary. fold F U j h n. rewrite Q.
 eexists. split;[eapply evstep_trans;[exact P1|exact P2]|].
 split;[exact R|]. split;[exact K|]. exists X,n2.
 split;[exact LX|]. split;[exact EX|]. split;[|reflexivity]. unfold trainMass. rewrite L2,L1. fold F. rewrite M. reflexivity.
Qed.
Lemma older_sizes n :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 q=2*p+4 /\ p+q=21*t0 n+55 /\ 16*q+24<=gap (p-1).
Proof.
 intros q p.
 destruct (lin3e201_apply.sizes n) as (H & L & _).
 assert (A:q=2*p+4).
 { unfold q,p,height,sizeM,countT,tsize,PEof,PK,sizeV. unfold lin3e197_dash.wide in L. lia. }
 split;[exact A|]. split;[unfold p,sizeV in *;lia|].
 pose proof (gapZ (p-1)) as G. replace (S (p-1)) with p in G by (unfold p,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin p ltac:(unfold p,sizeV;lia)) as D.
 rewrite <-p4_eq in D. assert (10<=p) by (unfold p,sizeV;lia). lia.
Qed.
Theorem second_train n d B l r c :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 PairInvO q p d B l r c ->
 exists out, c -[tm]->* out /\ tail0 q p d B l r out.
Proof.
 intros q p A. apply (older_train _ _ _ _ _ _ _ A).
 right. exact (proj2 (proj2 (older_sizes n))).
Qed.
