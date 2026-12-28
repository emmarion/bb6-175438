(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e121_to_e202_path e137_to_e293_walk e210_to_e690_price
 e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e326_to_e326_convert e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e89_to_e701_range
 e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e448_cross.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e221_loop lin3e36_resK lin3e368_origin lin3e137_cnt lin3e221_blocks lin3e221_place
 lin3e35_size lin3e221_cross lin3e20_asc lin3e9_unit lin3e212_merge lin3e92_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_merge ka i t w l r :=
 let P:=PK ka in let z:=Z.to_N (remT ka i (2+t)) in
 Arr l (blocks ka i t) P (exS P z) (exN P z) (6*LpN P-4) (trainS P (N.of_nat w) r).
Definition arrival_data ka i t :=
 let P:=PK ka in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z.
Theorem cross_placed n irr k t w l r c nn :
 let ka:=level n in let i:=firstIndex irr k in let N:=cntA (S n) irr in
 2*S k<=N -> fitsK ka nn -> pairBase ka irr k+4<=nn ->
 enables ka i t -> slot n irr k t (Placed w) l r c ->
 arrival_data ka i t /\
 c -[tm]->+ before_merge ka i t w (restAt ka irr N (S k) l) r.
Proof.
 intros ka i N C F J E (I & _ & A & _ & ->).
 fold ka N in I,A |- *.
 rewrite (split_at ka irr N k l I C).
 pose proof (proj1 (index_step ka irr k I)) as X. fold i in X.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (hl_K ka K) as L.
 rewrite <-X in E.
 destruct (cross_all ka nn _ t (restAt ka irr N (S k) l) (trainS (PK ka) (N.of_nat w) r)
    (6*LpN (PK ka)) K F J A E ltac:(clear - L;lia)) as (Y & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 rewrite <-X. exact (conj (conj Y (conj S1 (conj U D))) P).
Qed.
End lin3e448_cross.

Module lin3e450_end.
Import lin3r_rules lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e92_inv lin3e220_choice lin3e221_blocks
 lin3e221_place lin3e221_full lin3e220_merge lin3e448_cross lin3e223_token lin3e223_place lin3b1_jump lin3e213_train lin3m2_ahalf lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition after_wide ka i t w l r :=
 walkS l (blocks ka i t) (N.of_nat (5+countM ka i (2+t))) (frozenM ka i t w r).
Definition fullMerge ka i t :=
 forall l w r, 4100<=w -> exists rho m,
  (rho<LpN (sizeM ka))%N /\
  Z.of_N (demand (PK ka) rho)=billM ka i (2+t) /\
  (3*Z.of_N rho+Z.of_N m+3=gainM ka i (2+t))%Z /\
  (billM ka i (2+t)<4*p4 (sizeM ka))%Z /\
  before_merge ka i t w l r -[tm]->+ mergedM ka l (blocks ka i t) w r rho m.
Theorem full_overflow ka i t w l r :
 let q:=sizeM ka in let j:=2+t in let z:=upperP ka in
 3<=ka -> fullMerge ka i t -> arrival_data ka i t ->
 (2*p4 z<=Z.of_nat w)%Z ->
 atJ q (signedM ka i j w)=0%N /\
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\
 sufficient ka (countM ka i j) /\
 before_merge ka i t w l r -[tm]->+ after_wide ka i t w l r.
Proof.
 intros q j z K F (Y & _) W.
 assert (N0:5<=q) by (unfold q,sizeM,PEof,PK;lia).
 assert (Z0:S (S q)<=z) by (unfold z;rewrite (proj1 (sizes_upper ka));unfold q in *;lia).
 pose proof (compare_p4 6 z ltac:(lia)) as L. change (4096<=p4 z)%Z in L.
 pose proof (compare_p4 (S (S q)) z Z0) as L2. rewrite !fourS in L2.
 assert (W0:4100<=w) by (clear -L W;lia).
 destruct (F l w r W0) as (rho & m & I & D & G & Hi & R).
 pose proof (proj1 (cOv_spec (sizeM ka))) as Cv. fold q in Cv,Hi.
 assert (A:(signedM ka i j w+Z.of_nat (cOv q)<= -p4 z)%Z).
 { unfold signedM. fold j. unfold j. lia. }
 destruct (choose_merge ka i j rho m w l (blocks ka i t) 0 r (conj I (conj D G)) ltac:(lia))
   as (Q & _ & _ & Zero & T).
 destruct (T ltac:(unfold q in A;clear -A L;lia)) as [B X].
 split;[apply Zero;unfold signedM in A;(clear - A L Zero j q z;lia)|]. split;[fold q in B;lia|].
 split;[exact (carry_funds ka i j K Y)|].
 exact (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X)).
Qed.
Lemma wide_full ka i t : 3<=ka -> valOKh ka i (2+t) -> wide_band ka i (2+t) -> arrival_data ka i t -> fullMerge ka i t.
Proof.
 intros K V Band (Y & S1 & U & D) l w r W.
 destruct (wide_merge ka i (2+t) l (blocks ka i t) w r _ _ K ltac:(lia) V Band W Y S1 U D) as (rho & m & (I & Dm & G) & R).
 exists rho,m. split;[exact I|]. split;[exact Dm|]. split;[exact G|]. split;[|exact R].
 unfold wide_band in Band. unfold billM,sizeM. rewrite p4_eq.
 pose proof (lin3e449_band.high_ceiling ka K (remT ka i (2+t)) ltac:(clear - Band;lia)) as Hi.
 cbv zeta in Hi. unfold lin3e212_merge.debit.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PEof (PK ka))) ltac:(clear;lia)).
 clear - Hi H;lia.
Qed.
End lin3e450_end.

Module lin3e450_trail.
Import lin3r_rules lin3b2_rle lin3e221_blocks lin3e221_place lin3e221_full lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s lin3e326_tokens lin3e37_lean
 lin3e220_choice lin3e326_convert lin3e448_cross lin3e450_end lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wide_change ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> sufficient ka (countM ka i (2+t)) ->
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 TrL ka a t (N.of_nat (countM ka i (2+t)+3)) [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E S.
 destruct (frozen_runs ka i t w R) as [Rt H].
 exists Rt. split;[exact H|]. unfold after_wide. rewrite H.
 pose proof (proj2 (enable_down ka i t (t+1) K E ltac:(lia))) as C.
 assert (V1:valOKh ka i (t+1)) by (unfold valOKh in *;lia).
 set (m:=countM ka i (2+t)).
 pose proof (truncated_walk ka nn a t (N.of_nat (m+3)) Rt l K F A T) as L.
 cbv zeta in L. rewrite <-I in L.
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in L by lia.
 exact (L V1 C).
Qed.
Theorem full_truncated ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> fullMerge ka i t ->
 arrival_data ka i t -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 let g:=N.of_nat (countM ka i (2+t)+3) in
 (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 before_merge ka i t w l (den R 0inf) -[tm]->+ after_wide ka i t w l (den R 0inf) /\
 TrL ka a t g [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E B D W g.
 destruct (full_overflow ka i t w l (den R 0inf) K B D W) as (_ & Pay & S & P).
 destruct (wide_change ka nn a i t w l R K F A I T V E S) as (Rt & H & End).
 split;[exact (ample_trail _ _ K S)|]. split;[exact Pay|].
 exists Rt. exact (conj H (conj P End)).
Qed.
End lin3e450_trail.
