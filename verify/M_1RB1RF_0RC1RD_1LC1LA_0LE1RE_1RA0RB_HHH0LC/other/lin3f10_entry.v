From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e37_lean lin3e83_law lin3e92_crossz lin3e707_token lin3e714_reserve lin3e36_res lin3e96_ind lin3e705_end lin3e56_memo lin3e72_join lin3e111_conv lin3e109_num lin3e112_join lin3e123_ea lin3e84_seq lin3e72_ind lin3f10_mark lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room_arith r c z x a U :
 0<U -> 1<=r -> 0<=x -> 0<=z -> 1024*x<=z -> c*z<=U*a -> 32*U+r*U<=32*r*c ->
 z<=r*(a-32*x).
Proof.
 intros HU R X Z0 S A C.
 assert (A1:r*(c*z)<=r*(U*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (A2:(32*U+r*U)*z<=32*r*c*z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A3:r*U*(1024*x)<=r*U*z) by (apply Z.mul_le_mono_nonneg_l;nia).
 apply (Z.mul_le_mono_pos_l _ _ (32*U));[lia|]. nia.
Qed.
Theorem margin_fitsA r P k q b s ca cb :
 1<=r -> 256*p4 P<=p4 q ->
 32*UU+r*UU<=32*r*ca -> 32*UU+r*UU<=32*r*cb ->
 fitsA s ((k,1%nat,q,b),ca,cb) -> margin r (p4 P) k 1 q b s.
Proof.
 intros R S CA CB F. destruct s as [[[j Hd] p] Iv].
 destruct F as (F & K & hd & a & c & -> & H1 & (L1 & L2) & A & C).
 pose proof F as (-> & _ & -> & _).
 split;[exact F|]. exists (Z.min a c). split.
 - cbn [Mg]. split;[exact H1|]. lia.
 - cbn [zl]. unfold keep. replace (isV k) with false by (destruct k;[reflexivity|reflexivity|contradiction]).
   pose proof UU_pos as UP. pose proof (lin3e111_conv.p4_pos q) as Q0. pose proof (lin3e111_conv.p4_pos P) as P0.
   destruct (Z.min_spec a c) as [[_ ->]|[_ ->]].
   + apply (room_arith r ca _ _ a UU);try lia;assumption.
   + apply (room_arith r cb _ _ c UU);try lia;assumption.
Qed.
Theorem front_fitsA X k q bp s g1 g2 :
 fitsA s ((k,1%nat,q,bp),3*2^30,2^20) -> (64<=q)%nat -> p4 q=16*X -> 2^40<=X ->
 rN g1=1%nat -> rN g2=2%nat -> 87*X-8<=4*Z.of_N g1 -> Z.of_N g1<=64*X ->
 Z.of_N g2=8*X-2 ->
 exists d,vtrain s [g1;g2]=Some d /\
  fitsA d ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454).
Proof.
 intros F Q E XL R1 R2 L1 U1 E2.
 pose proof (BQ_UU q Q) as B0. pose proof (BQ_UU (S q) ltac:(lia)) as B1.
 rewrite p4S',E in B1. rewrite E in B0. unfold UU in *.
 change (2^32) with 4294967296 in *. change (2^40) with 1099511627776 in XL.
 assert (M:Amks ((k,1%nat,q,bp),3*2^30,2^20)
   [(1%nat,Z.of_N g1,Z.of_N g1);(2%nat,Z.of_N g2,Z.of_N g2)]
   ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454)).
 { apply (Am_cons _ _ ((k,1%nat,S q,1%nat),2^31,2^20+87*2^22-1)).
   - unfold Amk. rewrite p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^30) with 1073741824.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia.
   - apply (Am_cons _ _ ((k,1%nat,S (S q),2%nat),2^31-2^25,399507454));[|apply Am_nil].
     unfold Amk. rewrite !p4S',E. unfold UU.
     change (2^32) with 4294967296. change (2^31) with 2147483648. change (2^25) with 33554432.
     change (2^20) with 1048576. change (2^22) with 4194304.
     repeat split;try lia. }
 destruct (Amks_ok _ _ _ M [g1;g2] s) as (d & V & D).
 - constructor;[split;[exact R1|lia]|]. constructor;[split;[exact R2|lia]|constructor].
 - exact F.
 - exists d. split;[|exact D]. specialize (V []). rewrite app_nil_r in V. exact V.
Qed.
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
