(* lin3xs6_z_f10_entry: lin3f10_entry WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f10_entry. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e37_lean lin3e83_law lin3e92_crossz lin3e707_token lin3e714_reserve lin3xs6_z_e714_reserve lin3e36_res lin3e96_ind lin3e705_end lin3e56_memo lin3e72_join lin3e111_conv lin3e109_num lin3e112_join lin3e123_ea lin3e84_seq lin3e72_ind lin3f10_mark lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f10_entry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem margin_fitsA r P k q b s ca cb :
 1<=r<536870912 -> 256*p4 P<=p4 q ->
 32*UU+r*UU<=32*r*ca -> 32*UU+r*UU<=32*r*cb ->
 fitsA s ((k,1%nat,q,b),ca,cb) -> margin r (p4 P) k 1 q b s.
Proof. intros R S CA CB F. apply lin3xs6_rel.marginF_low;[lia|]. exact (lin3f10_entry.margin_fitsA r P k q b s ca cb ltac:(lia) S CA CB F). Qed.
Theorem child_entry m Fb :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 (4<=m)%nat -> Nat.even m=false -> leftCount m=1%nat ->
 exists d,vtrain (scE m Fb) [mark k i 3;L6K k]=Some d /\
  margin 17 (p4 (PK k)) K1 1 (PK k+4) 2 d.
Proof.
 intros k i M E L.
 destruct (last_index_odd m E L) as (X & T & _). fold k i in X,T.
 pose proof (mark_floor m M E L) as Fl. cbv zeta in Fl. fold k i in Fl.
 assert (A:(3<=k)%nat) by (unfold k;lia).
 destruct (mark_price k i 3 A ltac:(lia) X T) as ((_ & G) & R1).
 pose proof (large_scale k A) as (Q & _ & _).
 destruct (even_S m E) as [He Hm].
 destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V & _).
 assert (EQ:(4*lp (seqL m)+11-1=PK k+2)%nat) by (unfold PK,k;lia).
 pose proof (eb_start m Fb E) as S0. rewrite EQ in S0.
 assert (XL:2^40<=p4 (PK k)).
 { rewrite p4_eq. change (2^40) with (4^20). apply Z.pow_le_mono_r;unfold PK;lia. }
 assert (cap:capK k<=tokJ k i 3) by exact T.
 unfold capK in cap. rewrite p2_pow in cap.
 assert (0<2^(4*pK k+7)) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (front_fitsA (p4 (PK k)) K1 (PK k+2) _ _ (mark k i 3) (L6K k) S0
   ltac:(unfold PK;lia)) as (d & Vd & D).
 - replace (PK k+2)%nat with (S (S (PK k))) by lia. rewrite !p4S'. ring.
 - exact XL.
 - exact R1.
 - apply six_res.
 - unfold mark. lia.
 - exact G.
 - rewrite N2Z.inj_mul,LpF_eq. pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
   change (Z.of_N 6) with 6. lia.
 - exists d. rewrite EQ. split;[exact Vd|].
   replace (PK k+4)%nat with (S (S (PK k+2))) by lia.
   apply (margin_fitsA 17 (PK k) K1 _ 2 d (2^31-2^25) 399507454);
    [lia| | | |exact D].
   + replace (S (S (PK k+2))) with (S (S (S (S (PK k))))) by lia. rewrite !p4S'.
     pose proof (lin3e111_conv.p4_pos (PK k)). lia.
   + unfold UU. change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432. lia.
   + unfold UU. change (2^32) with 4294967296. lia.
Qed.
