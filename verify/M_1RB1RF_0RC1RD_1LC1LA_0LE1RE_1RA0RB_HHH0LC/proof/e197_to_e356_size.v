(* 24 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late
 e112_to_e216_room e12_to_e12_place e131_to_f79_base e133_to_e240_wake e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass
 e210_to_e690_price e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e37_to_e127_toti e50_to_e87_run e51_to_z07_low e54_to_e90_res
 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e78_to_e89_e83 e89_to_e701_range e93_to_e191_boundary
 e98_frz0_to_wake e9_to_e16_pi r_to_t_count s_frame_to_shed.
From L3 Require lin3e105_skel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e226_train.
Import lin3k_phi lin3e93_sweep lin3e136_gap lin3e208_value lin3e213_contact lin3e213_train lin3e214_end lin3e216_room.
Local Open Scope nat_scope.
Definition trainExit q p := q+p+2.
Lemma room_parent q p D : 10<=p -> p+4<=q<=4*p -> (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 let V:=value q D in let I:=(p4 (S q)-4-2*V-Z.of_nat (6*Lp p))%Z in
 lin3e204_room.debit q<=6*Lp p /\ (0<V /\ p4 p<=I /\
 12*Z.of_nat (trainExit q p)<=16*lin3e48_abse.absI I (lin3e17_val.dtsN p)+16)%Z.
Proof.
 intros P (Q & L) B V I.
 pose proof (scale_square _ P) as M.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 split.
 { unfold lin3e204_room.debit,lin3e204_body.cap. clear - X P L M. nia. }
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (base_range q).
 split;[unfold V,value;lia|].
 assert (Fits:(p4 p<=I)%Z).
 { pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A.
   rewrite !fourS in A. unfold I,V,value. rewrite fourS. lia. }
 split;[exact Fits|]. pose proof (amplification p I P Fits) as Amp.
 unfold trainExit. rewrite fourS in Amp. nia.
Qed.
End lin3e226_train.

Module lin3e240_guard.
Import List lin3k_phi lin3e38_lvk lin3e240_wake lin3e136_gap lin3e213_train lin3e213_contact lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales4 q p := (10<=p /\ p+3<=q<=3*p)%nat.
Definition within4 q I := 8<=I /\ 2*I<=3*p4 q.
Lemma wake_space q p : scales4 q p ->
 Z.of_nat (wakeCost q)+100<=p4 p /\ 64*p4 p<=p4 q /\
 Z.of_nat (6*Lp p)=8*p4 p-2.
Proof.
 intros (H & D). pose proof (scale_square p H).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as A. rewrite !fourS in A.
 pose proof (p4_Lp p) as B. rewrite fourS in B.
 split;[|lia].
 unfold wakeCost. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,<-mf_Z. unfold mfZ.
 assert (Z.of_nat q<=3*Z.of_nat p) by lia. nia.
Qed.
Theorem wake_guards q p I : scales4 q p -> within4 q I ->
 p4 q<=2*wakeV q p I /\ wakeV q p I<=4*p4 q.
Proof.
 intros H M. destruct (wake_space _ _ H) as (A & B & D).
 unfold wakeV,wakeF,within4 in *. lia.
Qed.
Lemma wake_band q D : (10<=q)%nat -> p4 q<=2*D -> 2*D<3*p4 q ->
 within4 q (value q D).
Proof.
 intros Q L U. pose proof (base_range q).
 pose proof (p4_lin q ltac:(lia)) as B. rewrite <-p4_eq in B.
 unfold within4,value. lia.
Qed.
End lin3e240_guard.

Module lin3e240_train.
Import List lin3e213_train lin3e240_guard lin3e240_wake lin3e116_abs lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition phase4 q I : sst := (KE,[0%nat],q,I).
(* A train of p pairs multiplies by P = 4^p. Its shortfall
   from exact multiplication is between zero and P^2. *)
Lemma train_limits q p I :
 scales4 q p ->
 ordinary KE q I p /\ bres (trv p I)=2%nat /\
 p4 p*(I-p4 p) <= trv p I <= p4 p*I.
Proof.
 intro H. destruct (wake_space _ _ H) as (A & B & D).
 unfold wakeCost in A. split.
 - left. split;[reflexivity|]. right. rewrite <-p4_eq. lia.
 - split;[destruct p;[destruct H;lia|apply bres_trv]|].
   assert (F:4<=p4 p) by lia. clear - F.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) F) as X. ring_simplify in X.
   pose proof (trv_formula p I) as E.
   ring_simplify in E. split;ring_simplify;lia.
Qed.
End lin3e240_train.

Module lin3e240_finish.
Import List lin3e82_word lin3e93_frz lin3e107_cfold lin3e240_wake lin3e17_val lin3e213_train lin3e240_guard lin3e116_abs lin3e240_train lin3e214_end
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition trainValue4 q p I := trv p (wakeV q p I).
Definition out4 q p g I : sst :=
 (K1,[0%nat],(2+(p+q))%nat,16*trainValue4 q p I+16-Z.of_nat g).
Lemma awake_train q p I :
 scales4 q p -> 8<=I -> 0<=wakeV q p I -> 0<=trainValue4 q p I ->
 wake_step [] q I p (awake q p I) /\
 vtrain (awake q p I) (dtsN p) = Some (phase4 (p+q) (trainValue4 q p I)).
Proof.
 intros H L M T. destruct (wake_space _ _ H) as (A & _ & D). split.
 - apply wake_paid;[destruct H;lia|exact L|lia|exact M].
 - exact (train_ends _ [0%nat] _ _ _ (proj1 (train_limits _ _ _ H)) T).
Qed.
Lemma behind4 q p I g :
 vtrain (awake q p I) (dtsN p) = Some (phase4 (p+q) (trainValue4 q p I)) ->
 bres (trainValue4 q p I)=2%nat -> 0<=trainValue4 q p I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros T B A. pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4,lval. rewrite B. cbn [hv].
   match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
(* A plain frozen word has the same exit at both incoming bands.
   Only a positive wake and a small fraction of the output width
   are needed before the final step. *)
Definition plain_ready q p I := 8<=I /\ p4 q<=16*wakeV q p I.
Lemma ready4 q p I : scales4 q p -> within4 q I -> plain_ready q p I.
Proof.
 intros H M. destruct (wake_guards _ _ _ H M). pose proof (four_pos q).
 split;[exact (proj1 M)|lia].
Qed.
Lemma plain_bounds q p I : scales4 q p -> plain_ready q p I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=32*J /\ J<=4*p4 (p+q).
Proof.
 intros H (A & L) J.
 assert (U:wakeV q p I<=4*p4 q) by (unfold wakeV,wakeF;lia).
 destruct (wake_space _ _ H) as (_ & D & _).
 destruct (train_limits _ _ (wakeV q p I) H) as (_ & R & T).
 split;[exact R|]. rewrite p4plus. unfold J,trainValue4.
 pose proof (four_pos p). nia.
Qed.
End lin3e240_finish.

Module lin3e240_pass.
Import List lin3r_rules lin3e98_frz0 lin3e107_cfold lin3e240_wake lin3e213_contact lin3e213_train lin3e240_guard lin3e240_finish lin3e77_real lin3m2_ahalf
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition left4 q p D B :=
 holding (out4 q p 0 (value q D)) (B+length (fzBL p (Nfz p))).
Theorem pass4 q p D B l r c :
 scales4 q p -> plain_ready q p (value q D) ->
 holding (KE,[],q,value q D) B l (WOv (S p) *> [S0]^^(Nfz p) *> r) c ->
 exists dst, c -[tm]->* dst /\
 left4 q p D B l r dst.
Proof.
 intros H M R. destruct (plain_bounds _ _ _ H M) as (B2 & T & _).
 pose proof (four_pos (p+q)). pose proof (four_pos q).
 destruct M as (A & L).
 destruct (awake_train _ _ _ H A ltac:(lia) ltac:(lia)) as (E & V).
 assert (P:1<=p) by (destruct H;lia).
 pose proof (finish_word _ _ _ _ _ _ _ (wake_plain p [] q _ 0 _ P E)
   (behind4 q p _ 0 V B2 ltac:(lia))) as Run.
 rewrite Nat.add_0_r in Run. rewrite WOv_fzB in R by exact P.
 exact (pass_word _ _ _ _ B l r _ Run R).
Qed.
End lin3e240_pass.

Module lin3e359_end.
Import lin3e82_word lin3e197_turn lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition end_size p := (2*p+tsize p)%nat.
Definition next_size p := (2+end_size p)%nat.
Definition afterDd q T := -32*T-48+64*p4 q.
Definition finishPay p := Z.to_nat (p4 (2*p)).
Lemma end_room p : (10<=p)%nat ->
 let q:=Z.of_nat (end_size p) in
 4*(mdZ q+1)+32*q+124<=p4 (2*p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (2*p) ltac:(lia)) as T.
 unfold mdZ,q,end_size,tsize. repeat (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *; progress cbn [Nat.add] in *).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_end p T : (10<=p)%nat -> bres T=2%nat ->
 let q:=end_size p in let z:=p4 (2*p) in
 100*z<=T<=2*p4 q-100*z ->
 vend (K1,[],q,T) true (N.of_nat (finishPay p)) =
 Some (KE,[0%nat],next_size p,afterDd q T-Z.of_nat (finishPay p)) /\
 12*Z.of_nat (next_size p)<=afterDd q T-Z.of_nat (finishPay p) /\
 afterDd q T<=p4 (S (next_size p)).
Proof.
 intros H B q z A. pose proof (end_room _ H) as R. cbv zeta in R. fold q z in R.
 pose proof (four_pos (2*p)) as P. fold z in P.
 assert (L:0<=mdZ (Z.of_nat q)) by (unfold mdZ;nia).
 assert (G:Z.of_nat (finishPay p)=z) by (unfold finishPay;fold z;lia).
 unfold next_size,afterDd. fold q. change (2+q)%nat with (S (S q)).
 rewrite base_scale,base_scale,fourS.
 split;[|lia]. unfold vend,lval. rewrite B,nat_N_Z. cbn [hv Nat.even].
 change (Z.of_nat 2) with 2.
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
End lin3e359_end.

Module lin3e360_gap.
Import lin3e35_kap lin3e36_res lin3e136_gap lin3e205_turn lin3e205_fall lin3e205_pair lin3e208_gaps lin3e197_turn lin3e216_room
 lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseE ka := 2*P0K ka+3.
Definition startCost ka := p4 (S (S (PbK ka))).
Lemma shift_gap ka i v :
 3<=ka -> i<=i0K ka -> (startCost ka<=Z.of_nat v)%Z ->
 (Z.of_nat (gap4 ka i v)=Z.of_nat v+offsetE ka i)%Z.
Proof.
 intros H J V. unfold startCost,PbK in V. rewrite !base_scale in V.
 pose proof (offset_bounds ka i H ltac:(lia)). unfold gap4. lia.
Qed.
End lin3e360_gap.

Module lin3e360_open.
Import lin3r_round lin3w_wipe lin3e16_res lin3e35_kap lin3e78_old lin3e96_ind lin3e137_cnt lin3e205_turn lin3e197_turn lin3e209_supply lin3e216_room
 lin3e213_train lin3e360_gap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition from_index m i :=
 resN (Lres m) (List.map (lin3e78_old.chk (S m+2)) (seq i (cntA m false-i))).
(* Removing a pair advances the left tape by two at every opening. *)
Lemma pair_at m i : i+2<=cntA m false ->
 from_index m i=resN (from_index m (i+2)) [chk (S m+2) i;chk (S m+2) (S i)].
Proof.
 intro H. unfold from_index.
 replace (cntA m false-i) with (S (S (cntA m false-(i+2)))) by lia.
 replace (i+2) with (S (S i)) by lia. reflexivity.
Qed.
Lemma from_pair m i : i+2+2<=cntA m false ->
 from_index m (i+2)=lin3e486_front.two_in (S m+2) i (from_index m (i+2+2)).
Proof. apply pair_at. Qed.
Lemma funds_next ka : 3<=ka ->
 (64*p4 (baseE ka)<=p4 (S (next_size (P0K ka))))%Z.
Proof.
 intro H.
 pose proof (compare_p4 (S (S (S (baseE ka)))) (S (next_size (P0K ka)))
   ltac:(unfold baseE,next_size,end_size,tsize;lia)) as T.
 rewrite base_scale,base_scale,fourS in T. lia.
Qed.
End lin3e360_open.

Module lin3e360_lower.
Import lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3e36_ar lin3e196_short lin3e17_val lin3e205_arrival lin3e89_arr lin3e91_irr
 lin3e213_train lin3e360_gap lin3e214_end lin3e93_sweep lin3e484_width lin3e196_spill.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma base_square ka :
 let z:=p4 (P0K ka) in p4 (baseE ka)=64*z*z.
Proof.
 intro z. replace (baseE ka) with (3+(P0K ka+P0K ka))%nat by (unfold baseE;lia).
 rewrite !p4plus. change (p4 3) with 64. unfold z. ring.
Qed.
Lemma value_identity ka i :
 let z:=p4 (P0K ka) in
 15*(arriveV ka i+p4 (S (baseE ka)))=
   22*(16*z*(16*z))-480*z*atV ka i-112.
Proof.
 intro z. set (p:=P0K ka) in *.
 pose proof (base_square ka) as A. cbv zeta in A. fold p z in A.
 unfold arriveV,delta. fold p. rewrite absI_aff,dtsN_length.
 pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-!p4_eq in D |- *. rewrite (fourS p),fourS,A. fold z in D |- *.
 ring_simplify in D. ring_simplify. lia.
Qed.
(* The initial interval includes the first aligned pair at level five.
   Its value is bounded by the same digit estimate as the earlier pairs. *)
Lemma initial_value ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 0<=arriveV ka i<=p4 (S (baseE ka)).
Proof.
 intros K J. set (z:=p4 (P0K ka)).
 assert (A:0<=atV ka i<=z).
 { pose proof (first_room ka i K J) as I.
   pose proof (first_room ka 1 K ltac:(lia)) as O.
   rewrite (signal ka i K),fourS in I. rewrite (signal ka 1 K),fourS in O.
   pose proof (gk_GK ka K 0 1) as D. cbn [gk Nat.add] in D.
   apply (f_equal Z.of_N) in D. rewrite N2Z.inj_add in D.
   rewrite (pre_value ka i K J). unfold dZK,pZ,z in *. lia. }
 pose proof (value_identity ka i) as V. pose proof (base_square ka) as B.
 cbv zeta in V,B. rewrite fourS in V |- *. fold z in V,B.
 pose proof (four_pos (P0K ka)) as Zp. fold z in Zp. nia.
Qed.
End lin3e360_lower.

Module lin3e360_pair.
Import lin3e203_ret lin3e205_arrival lin3e205_pair lin3e197_span lin3e356_width lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sentE ka i :=
 (Z.of_nat (pair_width ka i) - offsetE ka i + arriveV ka i +
    p4 (S (baseE ka)) - 4*Z.of_nat (baseE ka) - 7)%Z.
Definition leftE ka i v :=
 (Z.of_nat v+offsetE ka i-exitCost (baseE ka) (arriveV ka i))%Z.
End lin3e360_pair.

Module lin3e359_turn.
Import lin3k_phi lin3e82_word lin3e136_gap lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition tailV p J :=
 (-J+3+p4 (S (tsize p)))/2-(2*p4 (wide p)-2).
Definition windowV p J :=
 bres J=1%nat /\
 997*p4 (S (wide p))<=J<=p4 (S (tsize p))-500*p4 (S (wide p)).
Lemma square_room p : (10<=p)%nat ->
 let q:=Z.of_nat (tsize p) in
 8*(mqZ q+1)+24*q+64<=p4 (wide p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (wide p) ltac:(unfold wide;lia)) as T.
 unfold mqZ,q,tsize. unfold wide in *. repeat (progress (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *)).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_turn p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=p4 (S (wide p)) in
 vmk (KV,[0%nat],q,J) (N.of_nat (6*Lp (wide p-1)))=Some (K1,[],q,tailV p J) /\
 Nat.even (bres (tailV p J))=true /\
 248*z<=tailV p J<=2*p4 q-498*z.
Proof.
 intros H (B & L & U) q z.
 pose proof (square_room _ H) as R. cbv zeta in R. fold q in R. assert (Zeq:z=4*p4 (wide p)) by apply fourS.
 pose proof (four_pos (S (wide p))) as A. fold z in A,L,U. fold q in U.
 assert (G:Z.of_N (N.of_nat (6*Lp (wide p-1)))=2*p4 (wide p)-2).
 { pose proof (p4_Lp (wide p-1)) as M1. replace (S (wide p-1)) with (wide p) in M1 by (unfold wide;lia). lia. }
 split.
 - unfold vmk,lval. rewrite B,G. cbn [hv]. change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1.
   repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
   reflexivity.
 - unfold tailV. fold q z. rewrite fourS in U |- *.
   destruct (bres_spec J) as (a & D & _). rewrite B in D. change (Z.of_nat 1) with 1 in D.
   split;[|lia]. destruct (bres_spec ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as (b & E & F).
   destruct (bres ((-J+3+4*p4 q)/2-(2*p4 (wide p)-2))) as [|[|[|[|t]]]];try reflexivity;lia.
Qed.
End lin3e359_turn.

Module lin3e359_train.
Import lin3e17_val lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e359_turn lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_margin a b I T :
 1<=a -> 248*(4*a)<=I<=2*b-498*(4*a) ->
 15*T=15*a*(I+2)-8*a*a-22 ->
 100*a<=T<=2*(a*b)-100*a.
Proof.
 intros A H E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj1 H)) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) (proj2 H)) as U.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) A) as R. ring_simplify in E. ring_simplify in L. ring_simplify in U. ring_simplify in R. split;ring_simplify;lia.
Qed.
Lemma regular_train p J : (10<=p)%nat -> windowV p J ->
 let q:=tsize p in let z:=(2*p)%nat in let V:=tailV p J in
 vtrain (K1,[],q,V) (dtsN z)=Some (K1,[],(z+q)%nat,trv z V) /\
 bres (trv z V)=2%nat /\
 100*p4 z<=trv z V<=2*p4 (z+q)-100*p4 z.
Proof.
 intros H W q z V. destruct (regular_turn _ _ H W) as (_ & B & K).
 replace (wide p) with (S z) in K by (unfold wide,z;lia). rewrite base_scale,fourS in K. fold q V in K. fold V in B.
 assert (ZP: (2<=z)%nat) by (unfold z;lia).
 pose proof (four_pos z) as Pos.
 assert (T:100*p4 z<=trv z V<=2*p4 (z+q)-100*p4 z).
 { rewrite p4plus. apply (train_margin _ _ V);[lia|lia|apply trv_formula]. }
 split.
 - apply train_ends;[right;exact (conj eq_refl B)|lia].
 - split;[destruct z;[lia|apply bres_trv]|exact T].
Qed.
End lin3e359_train.

Module lin3e359_walk.
Import lin3r_rules lin3d25_train lin3d27_death lin3e107_cfold lin3e17_val lin3c3_marker lin3e51_sweepv lin3e116_abs lin3e197_dash lin3e12_place
 lin3e209_supply lin3e359_turn lin3e359_train lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition returnV p J := afterDd (end_size p) (trv (2*p) (tailV p J)).
Definition fee p := tlenN (dtsN (2*p))+15.
End lin3e359_walk.

Module lin3e359_return.
Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3e107_cfold lin3e136_gap lin3c3_marker lin3e51_wake lin3e38_lvk
 lin3e50_btrain lin3e197_turn lin3e197_dash lin3e12_place lin3e203_ret lin3e209_supply lin3e213_train lin3e359_turn lin3e359_end
 lin3e359_walk lin3e93_sweep lin3e359_train lin3e51_sweepv lin3e17_val.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition trainE q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Db *> [S0]^^h *> r).
Theorem regular_return p J W G g : 10<=p -> windowV p J ->
 Rep (K1,[],tsize p,tailV p J) W G ->
 let q:=next_size p in let V:=returnV p J in
 (power q<=Z.of_nat g)%Z ->
 (0<=exitCost q V<=power q)%Z /\
 forall l j r, exists v,
 (Z.of_nat v=Z.of_nat (j+cl K1 [] W+N.to_nat G+fee p)+V+p4 (S q)-4*Z.of_nat q-3)%Z /\
 (p4 (S q)<=Z.of_nat v)%Z /\
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> trainR (dtr (wide p-1))
   (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp] (trainE q (remains q V g) r).
Proof.
 intros H A M q V R. set (b:=finishPay p).
 destruct (regular_train p J H A) as (T & B & F).
 destruct (regular_end _ _ H B F) as (E & L & U).
 change (12*Z.of_nat q<=V-Z.of_nat b)%Z in L. change (V<=p4 (S q))%Z in U.
 assert (Q:2<=q) by (unfold q,next_size,end_size;lia).
 pose proof (price_bound q V Q ltac:(lia)).
 assert (C:vobj (K1,[],tsize p,tailV p J) (OA (dtsN (2*p)) (N.of_nat b)) =
   Some (KE,[0],q,(V-Z.of_nat b)%Z)).
 { cbn [vobj]. rewrite T. exact E. }
 pose proof (lin3f79_base.vobj_ok _ _ _ C) as Step.
 cbn [olen1 objsV] in Step. rewrite Nat2N.id,Nat.add_assoc in Step.
 split;[lia|]. intros l j r.
 destruct (lin3e136_ev.close_after _ (fun r=>trainR (List.map N.to_nat (dtsN (2*p))) (Ddeath *> r))
   (fee p) KE q V b g W G Q L ltac:(lia) Step M l j r) as (v & Price & Low & Run).
 exists v. split;[exact Price|]. split;[lia|].
 replace (wide p-1) with (2*p) by (unfold wide;lia). rewrite dts_train by lia. exact Run.
Qed.
End lin3e359_return.

Module lin3e371_end.
Import List lin3r_rules lin3r_round lin3c3_marker lin3e38_lvk lin3e216_room lin3e214_end lin3e213_train lin3e213_contact lin3e203_ret
 lin3e213_pair lin3e136_gap lin3e359_return lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endHeight q p := S (p+q).
Definition endValue q p d := dvValue (p+q) (trainOut q p d).
Definition endToken q p d B :=
 let e:=endHeight q p in
 (Z.of_nat (B+trainMass p+10)+endValue q p d+p4 (S e)-4*Z.of_nat e-3)%Z.
Theorem train_stop q p d B l f r {c} :
 10<=p -> p+3<=q<=3*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z ->
 holding (KE,[],q,value q d) B l (mk6 *> end_train p f r) c ->
 let e:=endHeight q p in let V:=endValue q p d in
 (power e<=Z.of_nat f)%Z ->
 exists y b, (p4 (S e)<=Z.of_nat y /\ Z.of_nat y=endToken q p d B /\
 Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f /\ Z.of_nat b=Z.of_nat f-exitCost e V)%Z /\
 c -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (trainE e b r).
Proof.
 intros P Q (L & U) Ready e V G.
 assert (A:10<=p /\ p<=q<=3*p) by lia.
 pose proof (base_range q).
 assert (D:(2*value q d<3*p4 q)%Z) by (unfold value;lia).
 set (b:=Z.to_nat (p4 p)).
 set (t:=f-b).
 assert (J:10<=e) by (unfold e,endHeight;lia).
 assert (Eq:f=b+t).
 { assert (F:(p4 p<=power e)%Z) by (unfold power;rewrite <-p4_eq;apply compare_p4;unfold e,endHeight;lia).
   unfold t. lia. }
 set (s:=endpart b ([S0]^^t *> r)).
 rewrite split_train in Ready by lia. unfold endpart in Ready. rewrite Eq,lin3b1_jump.zeros_add in Ready.
 destruct (run_markers q p d B l s c ltac:(lia) Q L Ready) as (last & Run & Tail).
 pose proof Tail as (_ & Positive & _).
 destruct (cross_dv q p d B l b ([S0]^^t *> r) last A ltac:(lia) ltac:(pose proof (price _ _ A);lia) Tail)
    as (dst & Path & W & N & m & RepW & Len & ->).
 assert (Costs:(12*Z.of_nat e<=V-Z.of_nat b /\ V<=p4 (S e))%Z).
 { pose proof (lin3e214_end.upper q p d A ltac:(lia)).
   pose proof (compare_p4 p (p+q) ltac:(lia)).
   pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (four_pos 0).
   unfold V,endValue,dvValue,e,endHeight. rewrite !fourS. lia. }
 pose proof (price_bound e V ltac:(lia) ltac:(lia)).
 change (Rep (KE,[0],e,(V-Z.of_nat b)%Z) W N) in RepW.
 destruct (lin3e136_ev.settle KE e _ W N t ltac:(lia) RepW (proj1 Costs)
   ltac:(unfold exitCost in *;lia) l m r) as (y & Out & Low & Step).
 exists y,(remains e (V-Z.of_nat b) t). split.
 - cbn [lin3e107_cfold.clS] in Len. unfold massO in Len. unfold endToken. fold e V. cbn [lin3e136_gap.tofs] in Out. unfold remains,exitCost in *. lia.
 - eapply evstep_trans;[exact Run|]. eapply evstep_trans;[exact Path|apply progress_evstep;exact Step].
Qed.
End lin3e371_end.

Module lin3e359_size.
Import lin3t_round lin3b1_jump lin3e82_word lin3e107_cfold lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e204_marker lin3e204_room lin3e38_lvk lin3e208_gaps lin3e197_turn lin3e197_bounds
 lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stretch a b : S (S a)<=b -> (16*p4 (S a)<=p4 (S b))%Z.
Proof.
 intro H. pose proof (compare_p4 (S (S (S a))) (S b) ltac:(lia)) as E.
 rewrite (base_scale (S a)), (base_scale a) in E. lia.
Qed.
Lemma regular_exit p G : 10<=p -> permit p G ->
 (p4 (S (wide p))<=top_exit p G<=3*p4 (S (wide p)))%Z.
Proof.
 intros H M. destruct (child_path _ _ M) as (W & n & (L & V & _) & _).
 pose proof (Ew_ub W) as B. rewrite L,V,<-p4_eq in B.
 pose proof (span_limit _ _ ltac:(exact (Nat.le_trans 5 10 p ltac:(lia) H)) M).
 pose proof (wide_floor _ _ M).
 pose proof (stretch p (wide p) ltac:(unfold wide;lia)).
 unfold top_exit,wide in *. lia.
Qed.
Lemma low_exit p G : 10<=p -> permit p G ->
 (top_exit p G mod 4=3)%Z.
Proof.
 intros H (_ & _ & _ & A).
 destruct (W0_facts p ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (mass_formula (p-1)) as T. unfold trainMass in T.
 pose proof (first_scale p ltac:(lia)) as F.
 pose proof (fourS (p-1)) as P. replace (S (p-1)) with p in P by lia.
 unfold top_exit,span,afterE,afterI. unfold afterI in A. rewrite fourS in A,E,F |- *. rewrite (fourS (wide p)). lia.
Qed.
Lemma regular_supply ka i c x y :
 3<=ka -> i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 let p:=P0K ka in
 let h:=Z.of_nat (beyondDb ka i x y) in
 (Z.of_nat (payDb p)<=h<=3*p4 (S (wide p)) /\ h mod 4=1)%Z.
Proof.
 intros H J C D Y p h. unfold h.
 destruct (lin3e204_room.room _ _ _ _ H J C D) as (_ & _ & A & B).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 pose proof (enabled ka i c H ltac:(lia) C) as M.
 pose proof (regular_exit _ _ P M). pose proof (low_exit _ _ P M).
 pose proof (stretch (PbK ka) (wide (P0K ka)) ltac:(unfold wide,PbK;lia)).
 pose proof (p4_Lp (PbK ka)).
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as L. rewrite <-p4_eq in L.
 pose proof (four_pos (P0K ka)).
 unfold beyondDb,gdead,endI,postI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 unfold p,payDb. unfold backI,PbK in *. lia.
Qed.
End lin3e359_size.

Module lin3e359_mark.
Import lin3e208_marker lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma mark_arith z i t b :
 0<z -> 1000*z<=i -> i+5<=b ->
 15*t=15*z*(4*i+6-2*(4*z)+2)-8*z*z-22 ->
 1000*(z*z)<=64*t+152<=256*z*b-500*(z*z).
Proof. intros. nia. Qed.
Lemma mark_interval p I : (10<=p)%nat ->
 1000*p4 (S p)<=I -> I+11<=p4 (S (2*p+3)) ->
 1000*p4 (S (wide p))<=markV p I<=p4 (S (tsize p))-500*p4 (S (wide p)).
Proof.
 intros H A B.
 pose proof (trv_formula (S p) (I1of (shift0 I) p)) as T.
 assert (W:p4 (S (wide p))=p4 (S p)*p4 (S p)).
 { rewrite <-p4plus. f_equal. unfold wide. lia. }
 assert (Q:p4 (S (tsize p))=256*p4 (S p)*p4 (S (2*p+3))).
 { rewrite fourS. unfold tsize. rewrite p4plus,p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (S p)) as P.
 unfold markV. rewrite W,Q. unfold I1of in T |- *. rewrite <-p4_eq,base_scale in T |- *.
 assert (C:I<=shift0 I<=I+6) by (unfold shift0;destruct (Nat.even (bres I));lia).
 exact (mark_arith (p4 (S p)) (shift0 I) _ (p4 (S (2*p+3))) P ltac:(lia) ltac:(lia) T).
Qed.
End lin3e359_mark.

Module lin3e359_cross.
Import lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e107_cfold lin3e17_val lin3c3_marker lin3e51_wake lin3e204_marker
 lin3e205_arrival lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply
 lin3e359_size lin3e359_mark lin3e359_turn lin3e93_sweep lin3e205_turn lin3e356_width lin3e212_upper lin3e203_ret lin3e204_room lin3b1_jump lin3e136_gap lin3e196_short lin3r_round.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition marker ka i u :=
 markV (P0K ka) (arriveV ka (S (S i))-Z.of_nat (gap4 ka (S (S i)) u)).
Definition inputV ka i x y u := (marker ka i u-Z.of_nat (beyondDb ka i x y))%Z.
Definition first_cost p h :=
 tlenN (dtsN (S (S p)))+(14+h)+(6+6*Lp (wide p-1)).
(* Both openings read the same pair and the same train.  Spending d
   cells of the gap subtracts d from the reading and adds d to the mass. *)
Lemma opening_train ka i x y u :
 3<=ka -> S (S (S i))<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in let h:=beyondDb ka i x y in let J:=marker ka i u in
 (1000*p4 (S (wide p))<=J<=p4 (S (tsize p))-500*p4 (S (wide p)))%Z /\
 forall d l r, payDb p<=d<=h ->
 exists W G j, Rep (KV,[0],tsize p,(J-Z.of_nat d)%Z) W G /\
 j+cl KV [0] W+N.to_nat G+3=u+pair_width ka (S (S i))+tlenN (dtsN (S (S p)))+(14+d) /\
 input ka (S (S i)) u l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->+
 cfgK KV [0] W l j ([S0]^^(N.to_nat G) *> [S0]^^(h-d) *> mk6 *> r).
Proof.
 intros H K U p h J.
 destruct (lin3e205_pair.pair ka (S (S i)) u H ltac:(lia) (proj1 U)) as (X & n & L & E & Pair).
 pose proof (arrival_width _ _ _ _ _ Pair) as Width.
 pose proof (before_train ka (S (S i)) u H ltac:(lia) U) as F.
 pose proof (high_value ka (S (S i)) H ltac:(lia)) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 unfold marker in J. fold p in J,L,A,F,Q.
 set (g:=gap4 ka (S (S i)) u) in *.
 set (I:=(arriveV ka (S (S i))-Z.of_nat g)%Z) in *.
 assert (Lo:(1000*p4 (S p)<=I)%Z) by (unfold I;lia).
 assert (Hi:(I+11<=p4 (S (2*p+3)))%Z) by (unfold I;lia).
 split;[exact (mark_interval _ _ P Lo Hi)|].
 intros d l r D.
 pose proof (easy_train p I (N.of_nat d) P Lo Hi ltac:(unfold payDb in D;lia)) as T.
 assert (M:Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split;[intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (lin3f79_base.vobj_ok _ (OT (dtsN (S (S p))) (N.of_nat d)) _ T _ _ M l n
   ([S0]^^(h-d) *> mk6 *> r)) as (W & G & j & R & Path & Cost).
 rewrite nat_N_Z in R,Path. exists W,G,j. split;[exact R|]. split.
 - cbn [clS olen1] in Cost. rewrite !Nat2N.id in Cost. lia.
 - eapply progress_evstep_trans;[apply Pair|].
   cbn [objsV] in Path. rewrite !Nat2N.id,dts_dtsN in Path.
   change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in Path.
   unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by lia.
   unfold h,beyondDb in Path. fold (beyondDb ka i x y) in Path |- *. fold h.
   replace h with (d+(h-d)) at 1 by lia. rewrite zeros_add. exact Path.
Qed.
Theorem regular_marker ka i c x y u :
 3<=ka -> S (S (S i))<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in let J:=inputV ka i x y u in let h:=beyondDb ka i x y in
 (Z.of_nat h<=3*p4 (S (wide p)))%Z /\ windowV p J /\
 forall l r, exists W G j, Rep (K1,[],tsize p,tailV p J) W G /\
 j+cl K1 [] W+N.to_nat G+3=u+pair_width ka (S (S i))+first_cost p h /\
 input ka (S (S i)) u l
 (restE (S (PbK ka)) (endI ka i x y) ([S0]^^(6*Lp (wide p-1)) *> r)) -[tm]->+
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> r).
Proof.
 intros H K C D Y U p J h.
 destruct (regular_supply ka i c x y H ltac:(lia) C D Y) as (S1 & M1). fold p h in S1,M1.
 destruct (opening_train ka i x y u H K U) as (Bounds & Train). fold p h in Bounds,Train.
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 assert (Win:windowV p J).
 { unfold J,inputV. fold h. split;[unfold bres,marker,markV;lia|lia]. }
 split;[lia|]. split;[exact Win|]. intros l r.
 destruct (Train h l ([S0]^^(6*Lp (wide p-1)) *> r) ltac:(lia))
   as (W & G & j & R & Cost & Path).
 destruct (StepOKC_mk _ _ _ (proj1 (regular_turn p J P Win)) _ _ R l j r)
   as (Z & a & k & O & Path2 & Cost2).
 exists Z,a,k. split;[exact O|]. split.
 - cbn [clS] in Cost2. rewrite Nat2N.id in Cost2. unfold first_cost. lia.
 - rewrite Nat2N.id in Path2. rewrite Nat.sub_diag in Path.
   exact (progress_evstep_trans _ _ _ _ Path Path2).
Qed.
Theorem bounded_drop ka i x y u :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (0<=backI (PbK ka) (atV ka i) x)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in forall l r, exists v h,
 (p4 (S (tsize p))<=Z.of_nat v<=3*p4 (S (tsize p)))%Z /\
 (p4 (tsize p)<=Z.of_nat h)%Z /\ h<=y /\
 input ka (S (S i)) u l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->+
 lin3w_wipe.CHr l [2;v] [Tp] (end_train (tsize p) h (mk6 *> r)).
Proof.
 intros H K V Xb Y U p l r.
 destruct (opening_train ka i x y u H K U) as (Bounds & Train).
 pose proof (supply ka i x y H V Y) as D.
 set (h:=beyondDb ka i x y) in *. fold p in Bounds,D,Train,U.
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (tsize p+3)) ltac:(lia) ltac:(lia)) as Pos.
 fold (power (tsize p)) in Pos.
 destruct (Train (payDb p) l r ltac:(lia)) as (W & G & j & R & Cost & Path).
 pose proof (train_budget p u (pair_width ka (S (S i))) P (proj2 U)
    (early_width ka (S (S i)) H ltac:(lia))) as Bill.
 pose proof (lin3e38_lvk.p4_lin (S (wide p)) ltac:(unfold wide;lia)) as L. rewrite <-p4_eq in L.
 destruct (bounded_down (tsize p) W _ G (h-payDb p) j ltac:(unfold tsize;lia) R
     ltac:(unfold tsize,payDb,wide in *;lia) ltac:(lia) ltac:(lia) l (mk6 *> r))
   as (v & z & F & Less & (Low & _) & Down).
 exists v,z. split;[exact F|]. split;[exact Low|]. split.
 - pose proof (p4_Lp (S (PbK ka))).
   unfold h,beyondDb,gdead,endI,postI in Less. lia.
 - exact (progress_evstep_trans _ _ _ _ Path Down).
Qed.
End lin3e359_cross.

Module lin3e197_guard.
Import lin3e203_ret lin3k_phi lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span
 lin3e72_ind lin3e69_lci lin3e65_const lin3e91_chain lin3e121_lev lin3e79_room lin3e22_chk lin3e69_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma threshold_positive n : 0 <= thrD n.
Proof.
 pose proof (thr_ge n). pose proof (thrD_ge n).
 assert (J : 0 <= tAS n).
 { unfold tAS. destruct (Nat.even n) eqn:E.
   - destruct (lin3e72_join.memo_seq_closed n) as (_ & V & K & _).
     pose proof (tA_lb (S n) _ ltac:(lia) V K). nia.
   - exact (tA_pos _ E). }
 unfold cFS,LN_,aL in *. rewrite LpN_eq in *.
 pose proof (lin3e137_cnt.pow4_lin (S (lin3e56_memo.lp (seqL (S n))))).
 pose proof (Lp_Z (lin3e56_memo.lp (seqL (S n)))). lia.
Qed.
Definition minGap n :=
 let p := P0K (S (S n)+2) in
 10 * Z.of_nat (Lp p) - 4 - lin3d25_comp.Uout p - Kd p.
Lemma regular_gap n a : thrD n <= Z.of_N a ->
 let p := P0K (S (S n)+2) in
 gfar (S n) (Fb0of n a) - 4 - lin3d25_comp.Uout p - Kd p =
 minGap n + (Z.of_N a - thrD n).
Proof.
 intro H. pose proof (proj1 (reg_prem n a H)) as D.
 unfold gfar,Fb0of, gK,thrD,roomNeed,minGap. cbv zeta.
 rewrite Z2N.id by lia. rewrite LpN_eq. lia.
Qed.
Lemma range0 n : let p := P0K (S (S n)+2) in 0 <= minGap n <= 10*Z.of_nat (Lp p).
Proof.
 intros p. pose proof (Kd_nonneg p) as K.
 pose proof (KdU_bnd p ltac:(unfold p,P0K;lia)) as B.
 rewrite LpN_eq in B. unfold minGap. fold p.
 rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN.
 rewrite <- lin3d25_window.UoN_eq in B. unfold lin3d25_window.UoN in B. lia.
Qed.
Lemma toll_floor p G : permit p G -> 10*Z.of_nat (Lp p) < toll p G.
Proof.
 intro H. pose proof (wide_floor p G H) as D.
 unfold toll,exitCost. rewrite p4_eq. unfold wide.
 replace (S (2*p+1)) with (S p + S p)%nat by lia.
 rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
 pose proof (Lp_Z p). pose proof (Lp_pos p). nia.
Qed.
End lin3e197_guard.

Module lin3e328_base.
Import lin3r_rules lin3r_round lin3w_wipe lin3d26_debris lin3d27_death lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e96_ind lin3e137_cnt lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3e197_span lin3e196_entry lin3e136_gap lin3k_phi.
Local Open Scope nat_scope.
Theorem exit_base m (irr:bool) :
 let ka := S m + 2 in let i := if irr then 1 else 0 in
 exists X n c x Z j, opening_result ka i X n c x Z j /\
   forall gd R, DthAt m irr gd R -[tm]->+ leave m irr (Lres m) gd R X n x Z j.
Proof.
  intros ka i. assert (H:3<=ka) by (unfold ka;lia).
  assert (I:i<=i0K ka) by (unfold i,i0K;destruct irr;lia).
  destruct (open_pair ka i H I) as (X & n & c & D & T).
  pose proof D as (_ & _ & _ & _ & C).
  pose proof (enabled ka i c H ltac:(lia) C) as A.
  destruct (child_path _ _ A) as (Z & j & E & B).
  destruct (B 0inf 0inf) as (x & F & _).
  exists X,n,c,x,Z,j. split; [exact (conj D (conj F E))|].
  intros gd R. set (l:=resN (Lres m) (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2)))).
  destruct (B (ls l (frame X++[0;3+n])) ([S0]^^gd *> R)) as (y & J & R2).
  assert (x=y) by (unfold drop_spec in *;lia). subst y.
  eapply progress_trans; [|exact R2].
  assert (Size:2<=cntA m irr)
    by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m),irr;lia).
  unfold DthAt. cbv zeta. fold (kL m) (cntA m irr) ka i.
  replace (cntA m irr) with (S (S (cntA m irr-2))) at 1 by lia.
  apply (T l _ _ _ (6*Z.of_nat (Lp (P0K ka))-4)%Z
    (trainD (P0K ka-1) (DdE *> [S0]^^gd *> R))).
  - apply dstk_ge2.
  - reflexivity.
  - rewrite p4_Lp. pose proof (lin3c1_entry.Lp_ge5 (P0K ka) ltac:(unfold P0K;lia)). lia.
  - replace (Z.to_nat (6*Z.of_nat (Lp (P0K ka))-4)) with (6*Lp (P0K ka)-4) by lia.
    apply open_gap. unfold P0K. lia.
Qed.
End lin3e328_base.

Module lin3e208_bill.
Import lin3r_rules lin3r_round lin3w_wipe lin3e107_cfold lin3e136_gap lin3c3_marker lin3e93_sweep lin3e204_marker lin3e204_body.
Local Open Scope nat_scope.
Theorem parent_bill q I W G y :
 1<=q -> Rep (KE,[0],q,I) W G -> (16*Z.of_nat q+24<=I)%Z ->
 16*q+26<=y -> (0<=gdead (S q) (postI I y))%Z ->
 forall l n r, exists u, (Z.of_nat u = Z.of_nat (n+cl KE [0%nat] W+N.to_nat G)+4*I+3+p4 (S (S q))-4*Z.of_nat q)%Z /\ (p4 (S (S q)) <= Z.of_nat u)%Z /\
 cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> mk6 *> postY y r) -[tm]->*
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S q) (postI I y) r).
Proof.
 intros A H F B D l n r.
 destruct (lin3e136_ev.plain_marker 0 q I W G (y-2) H ltac:(lia) ltac:(lia) l n (mk6 *> r))
   as (T & U & k & P & Enough & R & C).
 destruct (lin3e136_gap.death KE 0 (S q) (postI I y) T U ltac:(lia) P Enough D l k (mk6 *> r))
   as (u & Y & Cost).
 cbn [lin3e136_gap.tofs] in Cost. unfold postI in Cost.
 exists u. split;[lia|]. split;[lia|]. rewrite post_split by lia.
 exact (evstep_trans _ _ _ _ R (progress_evstep _ _ _ Y)).
Qed.
End lin3e208_bill.

Module lin3e208_count.
Import lin3t_round lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e196_spill lin3e82_word lin3e136_gap lin3e196_short
 lin3e190_merge lin3e93_sweep lin3e484_width lin3b1_jump.
Local Open Scope nat_scope.
Lemma budget ka i n :
 3<=ka -> i<=i0K ka ->
 n<=atB ka i ->
 (Z.of_nat n<=10*p4 (S (P0K ka)))%Z.
Proof.
 intros A B H. unfold atB,full in H. rewrite cl_P in H by (discriminate||reflexivity).
 pose proof (width_bound ka (S i) A ltac:(lia)) as W. rewrite birth_width in W.
 pose proof (first_room ka (S i) A ltac:(lia)). pose proof (gap_range ka i A B).
 cbn [hc kT tlen length tc] in H. lia.
Qed.
End lin3e208_count.

Module lin3e356_parent.
Import lin3r_rules lin3k_phi lin3t_round lin3b1_jump lin3e82_word lin3d31_child lin3e35_kap lin3e36_res lin3e196_short lin3e197_turn lin3e196_born lin3e197_span lin3e204_marker lin3e204_body
 lin3e204_room lin3e204_normal lin3e38_lvk lin3e204_end lin3e208_count lin3e213_train lin3e136_gap lin3e208_bill
 lin3e93_sweep.
Local Open Scope nat_scope.
Theorem parent_sum ka i X n c x Z j y :
 3<=ka -> i<=i0K ka -> opening_result ka i X n c x Z j ->
 far_enough ka y ->
 forall l r, exists u, (Z.of_nat u <= 60*p4 (S (P0K ka)))%Z /\ (p4 (S (S (PbK ka))) <= Z.of_nat u)%Z /\
 resume l (frame X) (3+n) x y r -[tm]->*
 dead ka i x y l u r.
Proof.
 intros A J ((LS & ES & Nt & _ & C) & D & _) H l r.
 destruct (room ka i c x A J C D) as (Q & L & E & F).
 pose proof (four_pos (P0K ka)).
 destruct (resume_word (PbK ka) (atV ka i) X (x-2) (backI (PbK ka) (atV ka i) x)
   Q LS ES E ltac:(lia) ltac:(unfold backI; lia) ltac:(lia)) as (W & G & k & M & Cost & R).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as B. rewrite <-p4_eq in B.
 pose proof (p4_Lp (PbK ka)) as P.
 unfold far_enough in H.
 assert (U:(0<=gdead (S (PbK ka)) (endI ka i x y))%Z).
 { unfold gdead,endI,postI,backI. replace (S (PbK ka)-1) with (PbK ka) by lia.
   rewrite base_scale. lia. }
 destruct (parent_bill _ _ _ _ y Q M ltac:(unfold PbK in *;lia)
   ltac:(lia) U l (3*k+(3+n)) r) as (u & Exact & Bound & Y).
 exists u. split.
 2: { split; [exact Bound|]. unfold frame. rewrite body by (unfold debit in L; lia).
      eapply evstep_trans; [apply R|exact Y]. }
 pose proof (budget _ _ _ A J Nt) as N.
 unfold backI in *. unfold PbK in *.
 rewrite !base_scale in Exact. rewrite base_scale in F.
 pose proof (p4_Lp (P0K ka)). pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as LL. rewrite <-p4_eq in LL.
 lia.
Qed.
End lin3e356_parent.

Module lin3e407_stack.
Import lin3e203_ret lin3r_rules lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e17_any lin3e107_cfold lin3e196_short lin3e196_born
 lin3e204_marker lin3e205_arrival lin3e205_pair lin3e197_bounds lin3e197_span lin3e204_end lin3e359_end lin3e359_walk lin3e359_return
 lin3e356_width lin3e105_skel lin3e197_dash lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tagged (lim:Z*Z) d g :=
 (d<=Z.of_nat g<=fst lim /\ Z.of_nat g mod 4=snd lim)%Z.
Lemma debit_tag lim d g cost budget :
 tagged lim d g -> (0<=cost<=budget)%Z -> (budget<=d)%Z ->
 (cost mod 4=0)%Z ->
 tagged lim (d-budget) (Z.to_nat (Z.of_nat g-cost)).
Proof. unfold tagged. lia. Qed.
Lemma toll_mod p G : (lin3e197_span.toll p G mod 4=0)%Z.
Proof. unfold lin3e197_span.toll,lin3e203_ret.exitCost,afterE. rewrite p4S'. lia. Qed.
Lemma return_mod q p J : (exitCost q (returnV p J) mod 4=0)%Z.
Proof. unfold exitCost,returnV,afterDd. rewrite p4S'. lia. Qed.
Definition regular_window_tag m R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 tagged lim d g /\
 src -[tm]->+ dead ka 0 x y
 (resN (Lres m) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2))))
 u (lin3e197_span.behind (wide p) g R).
End lin3e407_stack.
