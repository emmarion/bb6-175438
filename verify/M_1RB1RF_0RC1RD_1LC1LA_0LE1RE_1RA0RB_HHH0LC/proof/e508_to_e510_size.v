(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_r14_win e28_to_e28_merge e35_to_e702_origin e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e508_dist.
Import lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_hcr lin3e93_sweep.
Definition part (y:N) i := (y / 4^N.of_nat i mod 4)%N.
Definition distance (y:N) w := p4 w-Z.of_N y mod p4 w.
Lemma quad_pos w : 0<p4 w.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma quad_step w : p4 (S w)=4*p4 w.
Proof. rewrite !p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma quad_plus a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma quad_le a b : (a<=b)%nat -> p4 a<=p4 b.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma dist_step y w : distance y (S w)=distance y w+(3-Z.of_N (part y w))*p4 w.
Proof.
 unfold distance,part. rewrite N2Z.inj_mod,N2Z.inj_div,N2Z.inj_pow,nat_N_Z.
 change (Z.of_N 4) with 4. rewrite <-p4_eq,quad_step,(Z.mul_comm 4).
 rewrite Z.rem_mul_r by (pose proof (quad_pos w);lia). ring.
Qed.
Lemma dist_le y a b : (a<=b)%nat -> distance y a<=distance y b.
Proof.
 intro H. induction H as [|b H IH];[lia|].
 rewrite dist_step. assert (L:(part y b<4)%N) by (unfold part;apply N.mod_lt;lia).
 pose proof (quad_pos b). nia.
Qed.
(* At length i the digit correction sD is at most 4i.  By
   3·valW = Tv+sD and 3·LpN = 4^(i+1)-1, this much clearance
   from the next power of four suffices at every new suffix. *)
Definition room y i := 4*Z.of_nat (S i)<=distance y (S i).

Lemma room_bound y i : room y i -> (valW (lowW y i)<LpN i)%N.
Proof.
 unfold room,distance. rewrite p4_eq.
 intro H. pose proof (pow4_L i) as Q.
 pose proof (T_rel (lowW y i)) as E.
 pose proof (proj2 (lin3r14_win.sD_NF_bnd _ (NF_lowW y i))) as B.
 rewrite lowW_length in B.
 pose proof (f_equal Z.of_N (Tv_lowW y i)) as V.
 rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z in V.
 change (Z.of_N 4) with 4 in V. lia.
Qed.

Lemma room_ok y b h : okW (lowW y b) ->
 (forall i, (b<i<=h)%nat -> room y i) -> okW (lowW y h).
Proof.
 intros O. induction h as [|h IH];[exact (fun _=>I)|]. intro R.
 destruct (le_dec (S h) b) as [L|L].
 - exact (lin3e28_merge.short_word b _ y L O).
 - pose proof (room_bound y _ (R (S h) ltac:(lia))) as V.
   rewrite LpN_S in V. cbn [lowW valW] in V. rewrite lowW_length in V.
   cbn [lowW okW]. split;[apply IH;intros i J;apply R;lia|].
   rewrite lowW_length. unfold pairOf in *. repeat destruct (_ =? _)%N;try exact I.
   cbn [offp] in V. lia.
Qed.
End lin3e508_dist.

Module lin3e508_bound.
Import lin3e93_sweep lin3e508_dist.
Definition residue15 y e x := exists z, 15*Z.of_N y=x+p4 e*z.
Lemma shrink15 y e f x a : (e<=f)%nat ->
 residue15 y f (x+p4 e*a) -> residue15 y e x.
Proof.
 intros E [z H]. exists (a+p4 (f-e)*z).
 replace (p4 f) with (p4 e*p4 (f-e)) in H
   by (rewrite <-quad_plus;f_equal;lia).
 rewrite H. ring.
Qed.
Lemma keep15 y e f x : (e<=f)%nat -> residue15 y f x -> residue15 y e x.
Proof.
 intros E H. apply (shrink15 y e f x 0 E). rewrite Z.mul_0_r,Z.add_0_r. exact H.
Qed.
Lemma dist_mod y e x : residue15 y e x ->
 0<distance y e /\ exists v,15*distance y e+x=p4 e*v.
Proof.
 intros [z H]. unfold distance. pose proof (quad_pos e).
 split;[pose proof (Z.mod_pos_bound (Z.of_N y) (p4 e) ltac:(lia));lia|].
 exists (15+15*(Z.of_N y/p4 e)-z). rewrite Z.mod_eq by lia.
 ring_simplify. lia.
Qed.
Lemma dist_big y e x : (2<=e)%nat -> residue15 y e x ->
 (x= -32 \/ 0<=x) -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros E H B C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct B as [->|B];[|lia].
   destruct e as [|[|e]];try lia. rewrite !quad_step in V.
   set (z:=p4 e*v). replace (4*(4*p4 e)*v) with (16*z) in V by (unfold z;ring).
   lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.
Lemma short_credit y i : (i<=2)%nat -> residue15 y 4 (-32) ->
 room y (S i).
Proof.
 intros I H. unfold room.
 destruct (dist_mod _ _ _ (keep15 y (2+i) 4 _ ltac:(lia) H)) as (D & v & V).
 destruct i as [|[|[|i]]];try lia.
 all: cbn [Nat.add] in *.
 all: first [change (p4 2) with 16 in V|idtac].
 all: try change (p4 3) with 64 in V.
 all: try change (p4 4) with 256 in V.
 all: lia.
Qed.
End lin3e508_bound.

Module lin3e508_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e83_law lin3e92_crossz lin3e93_sweep.
Definition factorY m j := 1479*1021^Z.of_nat (j-2)*p4 (2*m+5).
Lemma splitY ka i m j : (2<=j)%nat -> (i=m+2*j)%nat ->
 Yq ka i j=(87+30*p4 ka)*factorY m j.
Proof.
 intros J I. unfold Yq,cqK,lin3e83_law.uK,factorY.
 rewrite p2_pow,!p4_eq.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4. ring.
Qed.
Lemma factor_size m j : (2<=j<=m)%nat ->
 1<=factorY m j /\ 65536*factorY m j<=p4 (8*m+12).
Proof.
 intro J. unfold factorY.
 pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)).
 pose proof (quad_pos (2*m+5)).
 split;[nia|].
 assert (B:1021^Z.of_nat (j-2)<=p4 (5*(j-2))).
 { rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 apply Z.le_trans with (p4 (14+5*(j-2)+(2*m+5))).
 - rewrite (quad_plus (14+5*(j-2))), (quad_plus 14). change (p4 14) with 268435456. nia.
 - apply quad_le. lia.
Qed.
Lemma factor_fits ka m j : (2<=j<=m)%nat ->
 let x:=factorY m j in let a:=87*x-32 in let b:=30*x+320 in
 let r:=(8*m+12)%nat in
 0<=a /\ 2*a<=p4 r /\ 0<=a+p4 ka*b /\ 2*(a+p4 ka*b)<=p4 (ka+r).
Proof.
 intros J x a b r. destruct (factor_size _ _ J) as [A B]. fold x r in A,B.
 pose proof (quad_pos ka). rewrite quad_plus. unfold a,b. repeat split;nia.
Qed.
Lemma shift_bound m : (8<=m)%nat -> 240*Z.of_nat (8*m+12)<=p4 (2*m).
Proof.
 intro M. induction M as [|m M IH].
 - change (p4 (2*8)) with 4294967296. lia.
 - replace (2*S m)%nat with (S (S (2*m))) by lia. rewrite !quad_step. lia.
Qed.
Lemma full_bound ka r : (1<=ka)%nat -> (6<=r)%nat ->
 120*Z.of_nat (2+(PK ka-1))<=p4 (ka+r).
Proof.
 intros K R. rewrite quad_plus. pose proof (quad_le 6 r R) as H. change (p4 6) with 4096 in H.
 pose proof (quad_pos ka). pose proof (pK_l ka).
 pose proof (lK_Z ka K) as E. rewrite <-p4_eq in E.
 unfold PK,pK in *. nia.
Qed.
End lin3e508_size.

Module lin3e508_sparse.
Import lin3s7_blk lin3e93_sweep lin3e508_dist lin3e508_bound.
Lemma quad_growth e : (5<=e)%nat -> 120*Z.of_nat e<=p4 e.
Proof.
 intro H. induction H;[change (p4 5) with 1024;lia|rewrite quad_step;lia].
Qed.
Lemma pay_at y i e x : (2<=e<=2+i)%nat ->
 residue15 y e x -> (x= -32 \/ 0<=x) -> 2*x<=p4 e ->
 120*Z.of_nat (2+i)<=p4 e -> room y (S i).
Proof.
 intros [L U] A B C F. unfold room. pose proof (dist_le y e (S (S i)) U).
 pose proof (dist_big _ _ _ L A B C). lia.
Qed.
Theorem sparse_credit y t k r a b P :
 (6<=t<=k)%nat -> (t<=r)%nat ->
 240*Z.of_nat r<=p4 t -> 120*Z.of_nat (2+P)<=p4 (k+r) ->
 0<=a -> 2*a<=p4 r ->
 0<=a+p4 k*b -> 2*(a+p4 k*b)<=p4 (k+r) ->
 residue15 y t (-32) -> residue15 y (k+r) (a+p4 k*b) ->
 okW (lowW y (S P)).
Proof.
 intros T J R U A B C D X Z. apply (room_ok y 0);[exact I|]. intros [|i] J0;[lia|]. set (w:=(2+i)%nat).
 destruct (le_dec w 4) as [E|E].
 { apply short_credit;[unfold w in E;lia|exact (keep15 y 4 t _ ltac:(lia) X)]. }
 destruct (le_dec w t) as [F|F].
 { apply (pay_at y i w (-32));try (unfold w in *;lia).
   + exact (keep15 _ _ _ _ F X).
   + pose proof (quad_pos w);lia.
   + apply quad_growth. lia. }
 destruct (le_dec w (2*r)) as [G|G].
 { apply (pay_at y i t (-32));try assumption;try (unfold w in *;lia).
 }
 destruct (le_dec w (k+r)) as [H|H].
 { assert (V:residue15 y k a) by (apply (shrink15 y k (k+r) a b);[lia|exact Z]).
   set (e:=Nat.min w k).
   assert (W:(r<=e /\ e<=w /\ e<=k /\ w<=2*e)%nat) by (unfold e;lia).
   apply (pay_at y i e a);try (unfold w in *;lia).
   + apply (keep15 _ _ _ _ (proj1 (proj2 (proj2 W))) V).
   + pose proof (quad_le r e ltac:(lia));lia.
   + destruct (le_dec w k).
     * unfold e. rewrite Nat.min_l by lia. apply quad_growth;lia.
     * unfold e in *. rewrite Nat.min_r by lia.
       assert (S:240*Z.of_nat k<=p4 k).
       { assert (L:forall x, (6<=x)%nat -> 240*Z.of_nat x<=p4 x).
         { intros x L. induction L;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. }
         apply L;lia. }
       unfold w in *. lia. }
  apply (pay_at y i (k+r) (a+p4 k*b));try assumption;unfold w in *;lia.
Qed.
End lin3e508_sparse.

Module lin3e510_size.
Import lin3e35_kap lin3e35_hcr lin3e508_dist lin3e508_size lin3e93_sweep.
Definition smallA f := 275+87*f.
Definition smallB f := 1600+30*f.
Definition widthR m := (8*m+24)%nat.
Definition childN ka := 92*((p4 ka-1)/3)+24.
Lemma room_t m : (18<=m)%nat -> 240*Z.of_nat (widthR m)<=p4 m.
Proof.
 intro M. unfold widthR. induction M;[change (p4 18) with 68719476736;lia|rewrite quad_step;lia].
Qed.
Definition smallFactor m f :=
 (5|f) /\ (p4 (m+4)|f) /\ 275<=smallA f /\ 32*smallA f<=p4 (widthR m) /\
 3200<=smallB f /\ 32*smallB f<=p4 (widthR m).
Lemma room_a m j : (2<=j<=m)%nat -> smallFactor m (1021*1025*factorY m j).
Proof.
 intro J. destruct (factor_size m j J) as [F B].
 split;[exists (1021*205*factorY m j);ring|]. split.
 - exists (1021*1025*1479*1021^Z.of_nat (j-2)*p4 (m+1)).
   unfold factorY. replace (2*m+5)%nat with (m+4+(m+1))%nat by lia. rewrite (quad_plus (m+4)). ring.
 - unfold widthR,smallA,smallB. replace (8*m+24)%nat with (8*m+12+12)%nat by lia.
   rewrite (quad_plus (8*m+12)). change (p4 12) with 16777216. lia.
Qed.
Lemma amount_child ka m f : (1<=ka)%nat -> smallFactor m f ->
 exists y:N, 15*Z.of_N y=smallA f+p4 ka*smallB f /\
 4*childN ka+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+widthR m).
Proof.
 intros K ([u E] & _ & L & B & D & H).
 pose proof (lK_Z ka K) as R. rewrite <-p4_eq in R.
 set (y:=125+320*Z.of_N (lK ka)+29*u+2*f*p4 ka).
 assert (A:15*y=smallA f+p4 ka*smallB f).
 { unfold smallA,smallB,y. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 assert (P:4*childN ka+7<=y).
 { unfold childN. replace ((p4 ka-1)/3) with (Z.of_N (lK ka))
    by (apply (Z.div_unique _ _ _ 0);lia). nia. }
 exists (Z.to_N y). rewrite Z2N.id by nia. rewrite (quad_plus ka). repeat split;clear - A P R L B H;nia.
Qed.
End lin3e510_size.
