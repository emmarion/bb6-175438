(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e108_l1s lin3e134_tok lin3e707_cost.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e108_to_xv8_fall e111_conv_to_int e134_to_i06_rear e17_to_e54_endl
 e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e707_token.
Import lin3e105_skel lin3e111_int lin3e35_kap lin3e35_hcr lin3e35_cst lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e93_sweep.
Local Open Scope Z_scope.
Definition broad k g := p4 (P0K k) <= Z.of_N g <= 64*p4 (PK k).
Definition mark k i j := Z.to_N (tokJ k i j-2).
Lemma large_scale k : (3<=k)%nat ->
 (N.to_nat 211<=P0K k)%nat /\ 256<=p4 (P0K k) <= p4 (PK k).
Proof.
 intro K. pose proof (p_big k K) as A. unfold pK in A.
 split;[lia|]. rewrite !p4_eq. change 256 with (4^4).
 split; apply Z.pow_le_mono_r;unfold PK;lia.
Qed.
Lemma last_gap k : (3<=k)%nat ->
 broad k (L6K k) /\ rN (L6K k)=2%nat.
Proof.
 intro K. split;[|apply six_res]. unfold broad. rewrite N2Z.inj_mul.
 change (Z.of_N 6) with 6. pose proof (large_scale k K) as (_ & A & B).
 pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,lin3e93_sweep.fourS in E. lia.
Qed.
Theorem mark_price k i j : (3<=k)%nat -> expOK i j ->
 capK k<=tokJ k i j -> broad k (mark k i j).
Proof.
 intros K E T.
 pose proof (tok_ub k K i j E) as U.
 rewrite <- (KRv_eq k K),KR_K in U by exact K.
 rewrite capK_L in T by exact K.
 pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,lin3e93_sweep.fourS in D.
 pose proof (large_scale k K) as (_ & A & B).
 unfold mark,broad. rewrite Z2N.id by lia. lia.
Qed.
End lin3e707_token.

Module lin3e707_train.
Import lin3e35_kap lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ceiling k := (4*P0K k+16)^2.
Lemma six_bound p P : p<=S P ->
 (4<=Z.of_N (6*lin3b1_jump.LpN p)<=64*p4 P)%Z.
Proof.
 intro H. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,lin3e93_sweep.fourS in E.
 pose proof (lin3e93_sweep.fourS P) as F.
 assert (M:(1<=p4 p<=p4 (S P))%Z).
 { rewrite !p4_eq. split;[change 1%Z with (4^0)%Z|];apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
End lin3e707_train.

Module lin3e331_unit.
Import lin3b2_rle lin3d25_train lin3e20_zone lin3e51_sweepv lin3e17_val lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma markers gs r : trailR gs r = trainR (map N.to_nat gs) r.
Proof. induction gs; [reflexivity|]. cbn [trailR map trainR]. rewrite IHgs. reflexivity. Qed.
Lemma packed_unit gs p g R :
 trailR gs (den (runsA p (Some g) R) 0inf) =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 rewrite markers,denA_some. unfold train. rewrite <-dts_dtsN. cbn [objsV]. now rewrite map_app,lin3d31_child.trainR_app.
Qed.
End lin3e331_unit.

Module lin3e708_poly.
Import lin3e134_tok.
Local Open Scope Z_scope.
Theorem full_room A u z :
 let Y:=5*z+2 in
 1024<=A -> 0<=u<=A -> 0<=z -> Y<=A -> 4*A<=15*Y ->
 3*(A*A)<=14-TA A u z<=3072*(A*A*A*A).
Proof.
 intros Y P U Z L H.
 assert (D:1024*A<=A*A) by nia.
 assert (C:1024*(A*Y)<=A*A*Y).
 { rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;unfold Y in *;lia. }
 assert (N:A*A*Y<=A*A*A) by (apply Z.mul_le_mono_nonneg_l;nia).
 assert (E:A*A*A*(-11*A)<=A*A*A*(4*A-15*Y)<=0).
 { split;[apply Z.mul_le_mono_nonneg_l|apply Z.mul_nonneg_nonpos];lia. }
 unfold TA. fold Y. unfold Y in L. lia.
Qed.
Lemma lean_room A u z :
 let Y:=5*z+2 in
 1024<=A -> 0<=u<=A -> 0<=z ->
 A<=5*Y -> 15*Y<4*A ->
 64*(A*A)<=TA A u z-2.
Proof.
 intros Y P U Z C D.
 pose proof (proj1 (ar_lean A u z P U Z C ltac:(unfold Y in *;lia))) as B.
 assert (G:A*A<=A*A*A) by nia.
 assert (L:A*A*A*1<=A*A*A*(4*A-15*Y)) by (apply Z.mul_le_mono_nonneg_l;nia).
 pose proof (ar_AA A P). lia.
Qed.
End lin3e708_poly.

Module lin3e708_power.
Import lin3e105_skel lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_token lin3e708_poly lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma power_units k :
 let A:=2^pK k in
 p4 (P0K k)=A*A /\ p4 (PK k)=16*(A*A*A*A).
Proof.
 intro A. unfold A. rewrite !p4_eq,!pow4_2 by lia.
 replace 16 with (2^4) by reflexivity. unfold PK,pK.
 split;rewrite <- !Z.pow_add_r by lia;f_equal;lia.
Qed.
Lemma over_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> Yq k i (S j)<=2^pK k.
Proof.
 intros K J X T.
 pose proof (proj1 (cross_Y k K i j ltac:(unfold expZ,expOK in *;lia)) T).
 pose proof (Yq_j1 k K i j J X). pose proof (A_big k K). lia.
Qed.
(* A price of at most A that uses the token up leaves a broad gap. *)
Theorem full_broad k i j :
 (3<=k)%nat -> expOK i j -> Yq k i j<=2^pK k -> tokJ k i j<=14 ->
 let g:=Z.to_N ((14-tokJ k i j)/3) in
 broad k g /\ rN g=1%nat.
Proof.
 intros K E L T g.
 pose proof (proj1 (full_Y k K i j E) T) as U.
 destruct (Yq_form k i j E) as (z & D & Z).
 rewrite D in L,U.
 pose proof (full_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z L U) as R. cbv zeta in R.
 rewrite <- (tokJ_TA k i j z D) in R.
 unfold g,broad,rN. split.
 - destruct (power_units k) as (A & B). rewrite A,B. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (apply Z.div_pos;lia).
   exact (gap_m4b k i j E).
Qed.
Theorem full_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> tokJ k i (S j)<=14 ->
 let g:=Z.to_N ((14-tokJ k i (S j))/3) in
 broad k g /\ rN g=1%nat.
Proof.
 intros K J E C. exact (full_broad k i (S j) K E (over_price k i j K J E C)).
Qed.
End lin3e708_power.

Module lin3e708_lean.
Import lin3e105_skel lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_token lin3e108_end
 lin3e708_poly lin3e708_power lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lean_token k i j :
 (3<=k)%nat -> expOK i j ->
 14<tokJ k i j<capK k ->
 64*p4 (P0K k)<=tokJ k i j-2 /\ broad k (mark k i j).
Proof.
 intros K E (L & U).
 assert (C:2^pK k<=5*Yq k i j).
 { destruct (Z_lt_ge_dec (5*Yq k i j) (2^pK k));[|lia].
   pose proof (proj2 (cross_Y k K i j E) l). lia. }
 assert (F:15*Yq k i j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k i j));[|lia].
   pose proof (proj2 (full_Y k K i j E) l). lia. }
 destruct (Yq_form k i j E) as (z & D & Z).
 rewrite D in C,F.
 pose proof (lean_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z C F) as R.
 rewrite <- (tokJ_TA k i j z D),<- (proj1 (power_units k)) in R.
 split;[exact R|]. pose proof (large_scale k K). unfold mark,broad. rewrite Z2N.id by lia. rewrite capK_L in U by exact K.
 pose proof (pow4_L (PK k)) as V. rewrite <-p4_eq,lin3e93_sweep.fourS in V. lia.
Qed.
Definition leanGap k i j :=
 let t:=tokJ k (i+2) j in
 Z.to_N (Z.of_N (mark k i j)-4*((t-14)/3)-12).
Theorem lean_price k i j :
 (3<=k)%nat -> expOK i j ->
 14<tokJ k (i+2) j<capK k ->
 broad k (leanGap k i j) /\ rN (leanGap k i j)=1%nat.
Proof.
 intros K E (L & U).
 assert (D:15*Yq k (i+2) j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k (i+2) j));[|lia].
   pose proof (proj2 (full_Y k K (i+2) j ltac:(unfold expZ,expOK in *;lia)) l). lia. }
 rewrite (lin3e105_model.Yq_shift k i j E) in D.
 pose proof (proj2 (band_Y k K i j E) ltac:(lia)) as Y.
 pose proof (proj2 (cross_Y k K i j E) ltac:(lia)) as X.
 destruct (mark_price k i j K E X) as (_ & Hi).
 pose proof (gap_m4a k i j E) as W.
 rewrite cap_A in U by exact K.
 destruct (power_units k) as (B & C).
 pose proof (proj2 (large_scale k K)) as G.
 unfold leanGap,mark,broad,rN in *. cbv zeta.
 split.
 - rewrite Z2N.id by lia. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   rewrite shift_m4,Z2N.id by lia. exact W.
Qed.
Lemma lean_floor k p r t :
 (1<=p)%nat -> 64*p4 (P0K k)<=t-2 ->
 t<=3*(UKg p-Z.of_N r)+14 -> (P0K k<=p)%nat.
Proof.
 intros A L H. rewrite UKg_gen in H by exact A.
 destruct (le_dec (P0K k) p) as [J|J];[exact J|].
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 assert (G:p4 (S p)<=p4 (P0K k)) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
End lin3e708_lean.

Module lin3e708_shape.
Import lin3e105_skel lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e108_l1s lin3e94_trunc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Inductive emitted k G n m : obL -> Prop :=
| long_unit g xs :
 broad k g -> rN g=1 -> Forall (broad k) xs -> length xs+1+m=n ->
 emitted k G n m (OFull (g,xs++[G]))
| short_unit p t g xs :
 P0K k<=p<PK k -> broad k (t-2)%N -> broad k g -> rN g=1 ->
 Forall (broad k) xs -> length xs+2+m=n ->
 emitted k G n m (OLean p (PK k-p-1) t g (xs++[G])).
Lemma markers_paid k i n j u :
 3<=k -> 2<=j -> j+u<=n+2 -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 Forall (broad k) (map (mark k i) (seq j u)).
Proof.
 intros K J B E C. apply Forall_forall. intros g H. apply in_map_iff in H as (t & <- & A).
 apply in_seq in A. unfold expOK in E.
 pose proof (tokJ_anti k i t (n+1) ltac:(lia) ltac:(lia) ltac:(lia)).
 apply (mark_price k i t K ltac:(unfold expOK;lia) ltac:(lia)).
Qed.
Lemma split_gaps k i n G m :
 m+2<=n ->
 nth (S m) (GsT k i n G) 0%N=mark k i (m+3) /\
 skipn (S (S m)) (GsT k i n G)=map (mark k i) (seq (m+4) (n-(m+2)))++[G].
Proof.
 intro H. unfold GsT. split.
 - rewrite app_nth1 by (rewrite length_map,length_seq;lia).
   rewrite (nth_indep _ 0%N (mark k i 0)) by (rewrite length_map,length_seq;lia).
   change (nth (S m) (map (mark k i) (seq 2 n)) (mark k i 0)=mark k i (m+3)).
   rewrite map_nth,seq_nth by lia. f_equal. lia.
 - rewrite skipn_app,length_map,length_seq,skipn_map,skipn_seq94.
   replace (S (S m)-n) with 0 by lia. replace (2+S (S m)) with (m+4) by lia.
   replace (S (S m)) with (m+2) by lia. reflexivity.
Qed.
End lin3e708_shape.

Module lin3e709_body.
Import lin3e35_kap lin3e35_hcr lin3e17_val lin3e707_token lin3e108_l1s lin3e707_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition core k o :=
 match o with
 | OFull _ => dtsN (PK k)
 | OLean p j t _ _ => lin3e108_l1.leanGs p j t ++ dtsN p
 end.
Definition lastG o := match o with OFull (g,_) | OLean _ _ _ g _=>g end.
Definition pending o := match o with OFull (_,gs) | OLean _ _ _ _ gs=>gs end.
Lemma inner_gap k p :
 P0K k<=p<PK k -> broad k (6*lin3b1_jump.LpN p)%N.
Proof.
 intros (A & B). split;[|exact (proj2 (six_bound p (PK k) ltac:(lia)))].
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as D. rewrite <-p4_eq,lin3e93_sweep.fourS in D.
 assert (G:(p4 (P0K k)<=p4 p)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
End lin3e709_body.

Module lin3e709_stage.
Import lin3e105_skel lin3e35_kap lin3e17_val lin3e707_token lin3e708_shape lin3e51_sweepv lin3e709_body.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition view k o := OA (core k o) (lastG o).
Lemma emission_counts k G n m o :
 emitted k G n m o ->
 broad k (lastG o) /\ rN (lastG o)=1 /\
 PK k<=length (core k o)<=PK k+1 /\
 length (core k o)+length (pending o)+m=PK k+n /\
 exists xs, pending o=xs++[G] /\ Forall (broad k) xs.
Proof.
 destruct 1 as [g xs A B X Y|p t g xs L T A B X Y];cbn [core lastG pending];
 rewrite ?app_length,?dtsN_length;try (unfold lin3e108_l1.leanGs;rewrite app_length,length_map,length_rev,length_seq);
 cbn [length];split;[exact A| |exact A|];split;[exact B| |exact B|];split;[lia| |lia|];
 split;[lia| |lia|];exists xs;auto.
Qed.
End lin3e709_stage.
