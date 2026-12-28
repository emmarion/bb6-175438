(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall
 e111_conv_to_int e111_to_e111_item e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From L3 Require lin3e123_chk lin3e707_cost.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e707_token.
Import lin3e105_skel lin3e111_int lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e35_cst lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok
 lin3e134_inst lin3e93_sweep.
Local Open Scope Z_scope.
Definition broad k g := p4 (P0K k) <= Z.of_N g <= 64*p4 (PK k).
Definition mark k i j := Z.to_N (tokJ k i j-2).
Lemma large_scale k : (3<=k)%nat ->
 (211<=P0K k)%nat /\ 64<=p4 (P0K k) <= p4 (PK k).
Proof.
 intro K. pose proof (p_big k K) as A. unfold pK in A.
 split;[lia|]. rewrite !p4_eq. change 64 with (4^3).
 split; apply Z.pow_le_mono_r;unfold PK;lia.
Qed.
Lemma last_gap k : (3<=k)%nat ->
 broad k (L6K k) /\ rN (L6K k)=2%nat.
Proof.
 intro K. split;[|apply six_res]. unfold broad. rewrite N2Z.inj_mul,LpF_eq.
 change (Z.of_N 6) with 6. pose proof (large_scale k K) as (_ & A & B).
 pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,p4S' in E. lia.
Qed.
Theorem mark_price k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 capK k<=tokJ k i j ->
 broad k (mark k i j) /\ rN (mark k i j)=1%nat.
Proof.
 intros K J E T.
 pose proof (tok_ub k K i j J E) as U.
 rewrite <- (KRv_eq k K),KR_K in U by exact K.
 rewrite capK_L in T by exact K.
 pose proof (pow4_L (PK k)) as D. rewrite <-p4_eq,p4S' in D.
 pose proof (large_scale k K) as (_ & A & B).
 unfold mark,broad. split.
 - rewrite Z2N.id by lia. lia.
 - pose proof (gap_m4a k i j J E). unfold rN.
   apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact H.
Qed.
End lin3e707_token.

Module lin3e707_train.
Import lin3e105_skel lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e707_guard lin3e707_cost lin3e707_token lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ceiling k := (4*P0K k+16)^2.
Definition snug k := safeFold (p4 (PK k)).
Lemma broad_read k j h q b s g :
 3<=k -> 64<=q<=ceiling k -> j<>KV -> snug k j h q b s ->
 broad k g -> exists d,vmk s g=Some d /\ snug k j h (S q) (rN g) d.
Proof.
 intros K (Q & U) J F (L & H).
 destruct (large_scale k K) as (A & B & C).
 apply safe_marker with (b:=b);try assumption;try lia.
 pose proof (small_cost (P0K k) q ltac:(lia) U).
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Theorem broad_train k j h gs g :
 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,64<=q -> q+length gs+1<=ceiling k ->
 snug k j h q b s ->
 exists d,vtrain s (gs++[g])=Some d /\ snug k j h (q+length gs+1) (rN g) d.
Proof.
 intros K J L G. induction L as [|x xs X L IH];intros q b s Q U F;cbn [length] in *.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F G) as (d & E & D).
   exists d. cbn [app vtrain]. rewrite E. replace (q+0+1) with (S q) by lia. auto.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F X) as (d & E & D).
   cbn [app vtrain]. rewrite E.
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia.
   exact (IH (S q) _ _ ltac:(lia) ltac:(lia) D).
Qed.
Lemma six_bound p P : p<=P ->
 (4<=Z.of_N (6*LpF p)<=64*p4 P)%Z.
Proof.
 intro H. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 assert (M:(1<=p4 p<=p4 P)%Z).
 { rewrite !p4_eq. split;[change 1%Z with (4^0)%Z|];apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
End lin3e707_train.

Module lin3e331_unit.
Import lin3b1_jump lin3b2_rle lin3d25_train lin3e20_zone lin3e0_fastphi lin3e108_l1 lin3e24_law lin3e51_vseg lin3e51_sweepv lin3e111_item lin3e123_chk
 lin3e17_val lin3e12_ret lin3d31_child lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma markers gs r : trailR gs r = trainR (map N.to_nat gs) r.
Proof. induction gs; [reflexivity|]. cbn [trailR map trainR]. rewrite IHgs. reflexivity. Qed.
Definition unit_segs p := [SD 1 (p-1); SD 0 1].
Lemma unit_expand p : 1<=p -> expand (unit_segs p)=dtsN p.
Proof.
 intros H. rewrite dtsN_dseg. destruct p as [|p]; [lia|].
 unfold unit_segs. replace (S p-1) with p by lia. cbn [expand exps]. rewrite app_nil_r.
 clear H. induction p as [|p IH]; [reflexivity|].
 cbn [dsegN app] in IH |- *. rewrite IH. reflexivity.
Qed.
Lemma explicit_gaps gs : expand (map SG gs) = gs.
Proof. induction gs; [reflexivity|]. cbn [map expand exps app]. now rewrite IHgs. Qed.
Lemma combined a b : expand (a++b)=expand a++expand b.
Proof. induction a; [reflexivity|]. cbn [app expand]. now rewrite IHa,app_assoc. Qed.
Definition packA gs p g := KA (map SG gs ++ unit_segs p) g.
Lemma packed_unit gs p g R : 1<=p ->
 trailR gs (den (runsA p (Some g) R) 0inf) =
 itemsV [XO (toS (packA gs p g))] (den R 0inf).
Proof.
 intro H. unfold packA,runsA. cbn [itemsV toS objsV].
 rewrite markers,trRuns_den,endRuns_den,combined,explicit_gaps,unit_expand by exact H.
 rewrite map_app,lin3d31_child.trainR_app. now rewrite dts_train by exact H.
Qed.
Definition fast_lean (k j:nat) (t:N) :=
 map (fun i => (6*LpF (k+i))%N) (rev (seq 1 j)) ++ [(t-2)%N;(6*LpF k)%N].
Lemma lean_fast k j t : leanGs k j t = fast_lean k j t.
Proof.
 unfold leanGs,fast_lean,frB. rewrite <- map_rev,map_map. f_equal.
 - apply map_ext. intro i. rewrite LpF_eq,LpN_eq. lia.
 - f_equal. f_equal. rewrite LpF_eq,LpN_eq. lia.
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
 replace (A*A*A*(-11*A)) with (-11*(A*A*A*A)) in E by ring.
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
 fold Y in B.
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
 pose proof (proj1 (cross_Y k K i j J ltac:(unfold expZ,expOK in *;lia)) T).
 pose proof (Yq_j1 k K i j J X). pose proof (A_big k K). lia.
Qed.
Theorem full_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> tokJ k i (S j)<=14 ->
 let g:=Z.to_N ((14-tokJ k i (S j))/3) in
 broad k g /\ rN g=1%nat.
Proof.
 intros K J E C T g.
 pose proof (over_price k i j K J E C) as L.
 pose proof (proj1 (full_Y k K i (S j) ltac:(lia) E) T) as U.
 destruct (Yq_form k i (S j) ltac:(lia) E) as (z & D & Z).
 rewrite D in L,U.
 pose proof (full_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z L U) as R. cbv zeta in R.
 rewrite <- (tokJ_TA k i (S j) z ltac:(lia) D) in R.
 unfold g,broad,rN. split.
 - rewrite Z2N.id by (apply Z.div_pos;lia).
   destruct (power_units k) as (A & B). rewrite A,B. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (apply Z.div_pos;lia).
   exact (gap_m4b k i (S j) ltac:(lia) E).
Qed.
End lin3e708_power.

Module lin3e708_lean.
Import lin3e105_skel lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_token lin3e108_end
 lin3e708_poly lin3e708_power lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma small_lean k p r : (3<=k)%nat ->
 (1<=p<PK k)%nat -> 3*(UKg p-Z.of_N r)+14<capK k.
Proof.
 intros K (A & B). rewrite UKg_gen by exact A.
 pose proof (pow4_L p) as L. rewrite <-p4_eq in L.
 rewrite capK_L by exact K. pose proof (pow4_L (PK k)) as E. rewrite <-p4_eq,p4S' in E.
 assert (G:p4 (S p)<=p4 (PK k)) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
Lemma lean_token k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 14<tokJ k i j<capK k ->
 64*p4 (P0K k)<=tokJ k i j-2 /\ broad k (mark k i j) /\ rN (mark k i j)=1%nat.
Proof.
 intros K J E (L & U).
 assert (C:2^pK k<=5*Yq k i j).
 { destruct (Z_lt_ge_dec (5*Yq k i j) (2^pK k));[|lia].
   pose proof (proj2 (cross_Y k K i j J E) l). lia. }
 assert (F:15*Yq k i j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k i j));[|lia].
   pose proof (proj2 (full_Y k K i j J E) l). lia. }
 destruct (Yq_form k i j J E) as (z & D & Z).
 rewrite D in C,F.
 pose proof (lean_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z C F) as R.
 rewrite <- (tokJ_TA k i j z ltac:(lia) D),<- (proj1 (power_units k)) in R.
 split;[exact R|]. pose proof (large_scale k K). unfold mark,broad,rN. split.
 - rewrite Z2N.id by lia. rewrite capK_L in U by exact K.
   pose proof (pow4_L (PK k)) as V. rewrite <-p4_eq,p4S' in V. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   exact (gap_m4a k i j J E).
Qed.
Definition leanGap k i j :=
 let t:=tokJ k (i+2) j in
 Z.to_N (Z.of_N (mark k i j)-4*((t-14)/3)-12).
Theorem lean_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 14<tokJ k (i+2) j<capK k ->
 broad k (leanGap k i j) /\ rN (leanGap k i j)=1%nat.
Proof.
 intros K J E (L & U).
 assert (D:15*Yq k (i+2) j<4*2^pK k).
 { destruct (Z_le_gt_dec (4*2^pK k) (15*Yq k (i+2) j));[|lia].
   pose proof (proj2 (full_Y k K (i+2) j J ltac:(unfold expZ,expOK in *;lia)) l). lia. }
 rewrite (Yq_i2 k K i j E) in D.
 pose proof (A_big k K) as (P & _).
 pose proof (proj2 (band_Y k K i j J E) ltac:(lia)) as Y.
 pose proof (proj2 (cross_Y k K i j J E) ltac:(lia)) as X.
 destruct (mark_price k i j K J E X) as ((_ & Hi) & _).
 pose proof (gap_m4a k i j J E) as W.
 rewrite cap_A in U by exact K.
 destruct (power_units k) as (B & C).
 pose proof (proj2 (large_scale k K)) as G.
 unfold leanGap,mark,broad,rN in *. cbv zeta.
 rewrite Z2N.id in Hi by lia. rewrite Z2N.id by lia.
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
Import lin3e105_skel lin3e35_kap lin3e37_lean lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e35_wok lin3e108_l1s
 lin3e94_trunc lin3e708_power lin3e708_lean.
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
 apply (proj1 (mark_price k i t K ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia))).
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
Definition emit k i n G m (tag:option nat) :=
 match tag with
 | None=>OFull (objT k i n m G)
 | Some p=>leanT k i n m p G
 end.
Theorem one_emitted k i n G m tag ms :
 3<=k -> m+2<=n -> expOK i (n+1) ->
 (capK k<=tokJ k i (n+1))%Z ->
 trlOK k i n G ((m,tag)::ms) ->
 emitted k G n m (emit k i n G m tag) /\
 expOK (i+2) (m+1+1) /\ (capK k<=tokJ k (i+2) (m+1+1))%Z /\
 trlOK k (i+2) (m+1) (L6K k) ms.
Proof.
 intros K N E C T.
 assert (V:expOK i (m+3)) by (unfold expOK in *;lia).
 assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 replace (m+1+1) with (m+2) by lia.
 destruct tag as [p|];cbn [trlOK] in T.
 - destruct T as (M & _ & H & U & B & Lo & Hi & _ & Next).
   split;[|split;[unfold expOK in *;lia|auto]].
   assert (P:1<=p) by (unfold hK in H;destruct (Nat.odd k);lia).
   assert (A:(14<tokJ k (i+2) (m+3)<capK k)%Z).
   { split.
     - pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia.
     - eapply Z.le_lt_trans;[exact Hi|]. apply small_lean;lia. }
   destruct (lean_token k (i+2) (m+3) K ltac:(lia) Y A) as (Price & W & _).
   pose proof (lean_floor _ _ _ _ P Price Hi) as Floor.
   destruct (lean_price k i (m+3) K ltac:(lia) V A) as (D & R).
   unfold emit,leanT. cbv zeta. destruct (split_gaps k i n G m N) as (J & Z).
   rewrite J,Z. apply short_unit;[lia| |exact D|exact R| |].
   + unfold mark in W. rewrite Z2N.inj_sub in W by lia. exact W.
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
 - destruct T as (M & B & A & Next). split;[|split;[unfold expOK in *;lia|auto]].
   replace (m+3) with (S (m+2)) in Y,A by lia.
   destruct (full_price k (i+2) (m+2) K ltac:(lia) Y B A) as (D & R).
   unfold emit,objT. replace (m+3) with (S (m+2)) by lia.
   apply long_unit;[exact D|exact R| |].
   + apply markers_paid with (n:=n);try assumption;lia.
   + rewrite length_map,length_seq. lia.
Qed.
End lin3e708_shape.

Module lin3e709_body.
Import lin3e105_skel lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e17_val lin3e707_token lin3e108_l1s lin3e707_train lin3e331_unit lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition core k o :=
 match o with
 | OFull _ => dtsN (PK k)
 | OLean p j t _ _ => fast_lean p j t ++ dtsN p
 end.
Definition lastG o := match o with OFull (g,_) | OLean _ _ _ g _=>g end.
Definition pending o := match o with OFull (_,gs) | OLean _ _ _ _ gs=>gs end.
Lemma inner_gap k p :
 P0K k<=p<PK k -> broad k (6*LpF p)%N.
Proof.
 intros (A & B). split;[|exact (proj2 (six_bound p (PK k) ltac:(lia)))].
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as D. rewrite <-p4_eq,p4S' in D.
 assert (G:(p4 (P0K k)<=p4 p)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
End lin3e709_body.

Module lin3e709_stage.
Import lin3e105_skel lin3e35_kap lin3e17_val lin3e707_token lin3e708_shape lin3e331_unit lin3e51_sweepv lin3e709_body.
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
 rewrite ?app_length,?dtsN_length;try (unfold fast_lean;rewrite app_length,length_map,length_rev,length_seq);
 cbn [length];split;[exact A| |exact A|];split;[exact B| |exact B|];split;[lia| |lia|];
 split;[lia| |lia|];exists xs;auto.
Qed.
End lin3e709_stage.
