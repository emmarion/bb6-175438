(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e360_to_e496_extra b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e110_to_e766_turn e112_to_e216_room e115_to_e211_gate
 e121_to_e202_path e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl e206_to_e482_bill e206_to_e618_low
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact
 e270_to_e615_leaf e318_to_i23_rows e331_to_e709_stage e33_to_e108_tow e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e488_to_e607_rise e494_to_h10_route e556_to_i44_tape e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept
 e89_to_e701_range f10_to_f10_stage v07_to_xw2_touch.
From L3 Require lin3e105_skel lin3e108_l1s lin3e212_merge lin3e35_kap lin3e705_end lin3e707_cost lin3e93_sweep lin3e9_inv lin3f14_gap lin3h94_tail
 lin3r_rules lin3xs8_ladcell.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e771_retry.
(* A paid row can retain its original marker on the first turn. *)
Import lin3e41_tow lin3e227_upper lin3e570_row lin3e695_edge lin3e716_iter lin3e729_row.
Local Open Scope nat_scope.
Local Opaque rowPrice tollL.
Lemma paid_keep d r u :
 lin3e664_prefix.viable d r -> readyRow d r u -> (tollL (dP d)<=rowPrice d r u)%Z ->
 forall t,canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 intros V Rd Tl. pose proof (lands _ _ _ Rd) as Long.
 destruct Rd as (_ & Rap & _ & Dig). pose proof (proj2 (first_iff d r u V Rap) Tl) as Fit.
 exact (keep_later d r u u (u/2) V Rap Long Dig (le_n _) (proj1 (lin3e664_prefix.usable d r u V))
   ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) Fit (forced_fit _ _ _ Rap Fit)).
Qed.
End lin3e771_retry.

Module lin3e787_after.
Import Individual62 lin3r_rules lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_blocks lin3e223_cycle lin3e223_place lin3e223_token lin3e368_origin
 lin3e369_cycle lin3e222_pair lin3e448_cross lin3e220_choice lin3e787_stop lin3e93_sweep lin3e221_cross lin3e368_carry lin3e451_pairs.
Local Open Scope nat_scope.
(* The tape at the refused contact of a half that began at the pair k,
   behind the word that its opening crossing placed. *)
Definition halfTape m irr k t W l r x dst :=
 let ka:=S m+2 in
 match x with
 | Opening=>False
 | Second=>placed_slot m irr (S k) (S t) W l r dst
 | Shorter=>before_merge ka (firstIndex irr k+2) (S t) W (leftFrom ka (firstIndex irr (S (S k))) l) r dst
 end.
(* The second half reads the word that the first full merge left, and has
   the older word behind it. *)
Definition afterFirst m irr k t W l r (four:bool) x dst :=
 let ka:=S m+2 in let i:=firstIndex irr k in let rest:=olderGap ka (cycleRear ka i t W) r in
 if four then match x with
  | Opening=>slot m irr (S (S k)) (S t) (countM ka (i+2) (S (2+t))+3) l rest dst
  | _=>halfTape m irr (S (S k)) (S t) (produced ka i t) l rest x dst
  end
 else halfTape m irr k t W l r x dst.
Lemma run_half m irr k t W l r c x :
 let ka:=S m+2 in let i:=firstIndex irr k in
 2*S (S k)<cntA m irr -> refusedAt ka i t x -> enables ka i t ->
 placed_slot m irr (S k) (S t) W l r c ->
 exists dst,c -[tm]->* dst /\ halfTape m irr k t W l r x dst.
Proof.
 intros ka i J Test Enabled H. assert (K:3<=ka) by (unfold ka;lia).
 destruct x;[contradiction (Test Enabled)|exists c;exact (conj (evstep_refl _ _) H)|].
 destruct Test as (_ & Two & _).
 destruct (arrive_placed ka i (S t) W (leftFrom ka (i+2+2) l) r K
   (late_cross ka _ _ (list_fits irr m (i+2+2) ltac:(unfold i,firstIndex;lia)) Two)) as (dst & Data & Run).
 unfold placed_slot,slot in H. rewrite index_next,Nat.add_sub in H. destruct H as (_ & ->). fold ka i.
 rewrite (left_pair ka (i+2) _ K (list_fits irr m (S (i+2)) ltac:(unfold i,firstIndex;lia))).
 exists dst. unfold halfTape. rewrite !index_next. exact (conj (progress_evstep _ _ _ Run) Data).
Qed.
Theorem run_after_first m irr k t W l r c four x :
 let ka:=S m+2 in let i:=firstIndex irr k in
 2*fourMore k<cntA m irr ->
 stopAt ka i t four x -> enables ka i t -> (2*p4 (upperP ka)<=Z.of_nat W)%Z ->
 placed_slot m irr (S k) (S t) W l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst m irr k t W l r four x dst.
Proof.
 intros ka i J Test Enabled R H. unfold fourMore in J.
 destruct four;[|exact (run_half m irr k t W l r c x ltac:(lia) Test Enabled H)].
 assert (K:3<=ka) by (unfold ka;lia).
 assert (U:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 assert (Fit:forall a,a<=i+6 -> lin3e78_old.fits ka (a+2)).
 { intros a I. apply (list_fits irr). unfold i,firstIndex in *. lia. }
 destruct Test as ((_ & Full) & Stop).
 destruct (through_slots ka i (S t) W (leftFrom ka (i+6) l) r (upperP ka) K
   (late_full ka _ _ (Fit (i+2) ltac:(lia)) Full) U R) as (_ & Path & Next).
 unfold placed_slot,slot in H. rewrite index_next,Nat.add_sub in H. destruct H as (_ & ->). fold ka i.
 rewrite (left_pair ka (i+2) _ K (Fit (S i) ltac:(lia))). replace (i+2+2) with (i+4) by lia.
 rewrite (left_pair ka (i+4) _ K (list_fits irr m (S (i+4)) ltac:(unfold i,firstIndex;lia))). replace (i+4+2) with (i+6) by lia.
 assert (E:firstIndex irr (S (S k))=i+4) by (unfold i,firstIndex;lia).
 assert (Later:enables ka (i+4) (S t) -> x<>Opening -> exists dst,
  lin3e494_front.placed ka i (S t) (residual ka (i+2) 2 (residual ka (i+4) 2 (leftFrom ka (i+6) l))) W r -[tm]->* dst /\
  halfTape m irr (S (S k)) (S t) (produced ka i t) l (olderGap ka (cycleRear ka i t W) r) x dst).
 { intros C _. destruct (Next (late_cross ka _ _ (Fit (i+4) ltac:(lia)) C)) as (_ & Run).
   destruct (run_half m irr (S (S k)) (S t) (produced ka i t) l (olderGap ka (cycleRear ka i t W) r) _ x
     ltac:(lia) ltac:(rewrite E;exact Stop) ltac:(rewrite E;exact C)
     ltac:(unfold placed_slot,slot;rewrite index_next,Nat.add_sub,E;replace (i+4+2) with (i+6) by lia;exact (conj (proj2 C) eq_refl))) as (dst & End & Tape).
   exists dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) End) Tape). }
 destruct x;cbv beta iota delta [afterFirst].
 - eexists. split;[exact (progress_evstep _ _ _ Path)|].
   unfold slot. rewrite !index_next,Nat.add_sub. fold ka i. replace (i+2+2) with (i+4) by lia.
   rewrite (left_pair ka (i+4) _ K (list_fits irr m (S (i+4)) ltac:(unfold i,firstIndex;lia))). replace (i+4+2) with (i+6) by lia.
   split;[exact (proj2 (enable_down ka _ _ (1+S t) ltac:(lia) (proj1 Full) ltac:(lia)))|].
   rewrite <-Nat.add_assoc, (Nat.add_comm _ (3+2)). reflexivity.
 - exact (Later (proj1 Stop) ltac:(discriminate)).
 - exact (Later (proj1 Stop) ltac:(discriminate)).
Qed.
End lin3e787_after.

Module lin3v20_arrive.
(* Both origins shift from date Q into the same first placement.
   The stop test determines how much further the tape advances. *)
Import lin3e221_place Individual62 lin3r_rules lin3b2_rle lin3e227_relay lin3h05_origin lin3e221_blocks lin3e137_cnt lin3e93_sweep lin3e96_ind
 lin3e368_origin lin3e223_cycle lin3e223_place lin3e224_rear lin3e787_stop lin3e787_after lin3h07_shift.
Local Open Scope nat_scope.
Local Opaque upperP.
Definition afterShift o m Q Rr j d four x dst :=
 let ka:=S m+2 in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 gates ka b u /\ exists s y,carryData ka b u s y /\
 let w:=lowerGap ka j d (bigToken s y) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 afterFirst m o (pairsO o Q) d w (Lres m) (den Rr 0inf) four x dst.
Theorem stop_arrival o m Q Rr four y c :
 let ka:=S m+2 in let k:=pairsO o Q in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 2*fourMore k<cntA m o ->
 stopAt ka j d four y -> enables ka j d -> lin3i39_tail.beforeShiftO o m Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\ afterShift o m Q Rr j d four y dst /\ firstIndex o k=j.
Proof.
 intros ka k b u j d Count Test En (Full & s & x & C & ->).
 assert (A:gates ka b u).
 { apply (lin3e308_test.next_paid ka b u ltac:(unfold ka;lia) Full). replace (b+8) with j by (unfold j,nextEight;lia). exact En. }
 destruct (shift_placeO o m Q s x (den Rr 0inf) (Nat.lt_le_incl _ _ Count) A En C) as (Bound & mid & Move & Placed).
 pose proof (shift_pair o Q) as Ej. fold k in Ej. fold b j in Ej. rewrite <-Ej in Test,En.
 destruct (run_after_first m o k d _ _ _ mid four y Count Test En Bound Placed) as (dst & Run & After).
 exists dst. split.
 - exact (progress_evstep_trans _ _ _ _ Move Run).
 - split;[|exact Ej]. split;[exact A|]. exists s,x. exact (conj C (conj Bound After)).
Qed.
End lin3v20_arrive.

Module lin3f15_child.
Import lin3e223_place lin3e35_kap lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Definition rearPrice k cr :=
 charge (2*PK k+3) (2*PK k+3) (bneed (2*PK k+3)) (N.of_nat cr) /\
 (p4 (upperP k)<=Z.of_N (N.of_nat cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z.
End lin3f15_child.

Module lin3f16_price.
Import lin3e221_place lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e38_lvl lin3e42_fast lin3e223_place lin3e237_value lin3e105_skel
 lin3e724_tok lin3e724_save lin3e229_hit lin3e288_reserve lin3e221_blocks lin3e221_full lin3e223_cycle lin3e224_rear lin3e224_balance lin3e92_inv
 lin3e92_crossz lin3e115_entry lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma merged_rem k i t :
 (3<=k)%nat -> mergeOK k i t ->
 let x:=remT k i (2+t) in 0<=x /\ 4*x<=4^Z.of_nat (PK k) /\ x mod 4=1.
Proof.
 intros K ((V & C) & B) x.
 destruct (remT_range k K i (2+t) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & _).
 unfold bandR in B. apply Z.leb_le in B. fold x in A1,B.
 fold x in A1,B. split;[lia|]. split;[lia|].
 exact (lin3e492_rem.rem_four k i (2+t) K ltac:(unfold expOK,valOKh in *;lia)).
Qed.
(* The last remainder gives the same price ceiling for an ordinary
   carry and for the full fourth merge. Only the floor uses its band. *)
Theorem child_price k i t s m :
 (3<=k)%nat -> mergeOK k i t -> mergeOK k (i+2) (S t) ->
 enables k (i+4) (S t) -> carryData k i t s m ->
 let y:=remT k (i+6) (2+S (S t)) in let z:=Z.of_N (bigToken s m)-2 in
 y<=6*4^Z.of_nat (PK k) ->
 z<=32*p4 (upperP k) /\ z mod 4=3 /\
 (4*y<=4^Z.of_nat (PK k) -> 4*p4 (upperP k)<=z).
Proof.
 intros K G M2 E3 C y z x1.
 pose proof (merge_exp _ _ _ G) as E.
 destruct C as [e C]. destruct (data_at k i t s m e K E C) as (Eq & _).
 destruct (three_direct k i t K E) as (B1 & B2 & B3).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & b2).
 pose proof (enabled_rem k _ _ K E3) as c0.
 assert (Ey:expOK (i+6) (2+S (S t))) by (unfold expOK in *;lia).
 pose proof (lin3e492_rem.rem_four k (i+6) (2+S (S t)) K Ey) as x2.
 pose proof (rem_nonneg k (i+6) (2+S (S t)) K Ey) as x0.
 unfold y in *. change (2+S t)%nat with (S (2+t)) in *.
 change (2+S (S t))%nat with (S (S (2+t))) in *.
 rewrite B1 in b0,b1,b2. rewrite B2 in c0. rewrite B3 in x0,x1,x2 |- *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 destruct (contact_line (PK k) _ _ _ z R (scale_four k K)
   b0 b1 c0 (conj x0 x1) ltac:(lia)) as (U & D & L & _).
 - unfold z. replace (Z.of_N (bigToken s m)-2-4) with (Z.of_N (bigToken s m)-6) by lia.
   rewrite Eq. unfold outputPsi,outputMass,deltaIn,hitCost,pc3. ring.
 - exact (conj U (conj D L)).
Qed.
Theorem carried_token k i t s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 let z:=Z.of_N (bigToken s m)-2 in
 4*p4 (upperP k)<=z<=32*p4 (upperP k) /\ z mod 4=3.
Proof.
 intros K (A & B & C & D) G.
 destruct (merged_rem _ _ _ K D) as (_ & L & _).
 destruct (child_price _ _ _ _ _ K A B C G ltac:(lia)) as (U & R & F).
 exact (conj (conj (F L) U) R).
Qed.
Import lin3e723_word lin3e51_wakef lin3e213_pair lin3e220_choice lin3f15_child lin3e93_sweep.
Theorem rear_price_at k i t j d s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 enables k j d -> enables k (j+2) (S d) ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s m)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K G C M1 M2 cr.
 destruct (carried_token k i t s m K G C) as ((T1 & T2) & T3).
 set (X:=bigToken s m) in *. set (z:=Z.of_N X-2) in *.
 destruct (enabled_rem _ _ _ K M1) as (a0 & a1).
 destruct (enabled_rem _ _ _ K M2) as (b0 & b1).
 set (a:=remT k j (2+d)) in *. set (b:=remT k (j+2) (2+S d)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M. pose proof (proj1 R) as L.
 pose proof (A_big _ L) as A. pose proof (lin3e93_sweep.four_pos (upperP k)) as Y.
 assert (Hold:hold (PK k) (Z.to_N z) a=N.of_nat (lowerGap k j d X)).
 { unfold hold,gz,lowerGap. rewrite Z2N.id by lia.
   rewrite (KR_R _ L),(UK_R _ L). unfold z,a. lia. }
 assert (Saved:save (PK k) (Z.to_N z) a b=N.of_nat cr).
 { unfold save,word. rewrite Hold. unfold cr,cycleRear,residueM,lin3e220_branches.remain,signedM,
     lin3e220_merge.billM,lin3e212_merge.debit,sizeM,PEof.
   replace (2*PK k+4)%nat with (2*S (PK k)+2)%nat by lia.
   change (2+S d)%nat with (S (2+d)) in b. unfold b. lia. }
 destruct (word_charges (PK k)) as (_ & Pay & U & D). specialize (D M).
 destruct (save_costed (PK k) a b z (bneed (2*PK k+3)) R M a0 a1 ltac:(lia) ltac:(change (5*p4 (upperP k)<=4*z<=128*p4 (upperP k) /\ z mod 4=3);lia)
   ltac:(split;lia)) as (Pr & Digit).
 rewrite Saved in Pr,Digit. change (Pnx (PK k)) with (upperP k) in Pr.
 split;[split|exact Digit].
 - apply charge_width;[exact (child_length _ (proj1 (proj2 R)))|lia|lia|lia|unfold bneed in *;lia].
 - lia.
Qed.
End lin3f16_price.

Module lin3v04_gain.
Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e42_fast lin3e223_place lin3e722_gap lin3e105_skel lin3e92_inv lin3f14_gap lin3e220_merge
 lin3e220_choice lin3e93_sweep lin3e221_blocks lin3e92_crossz.
Local Open Scope Z_scope.
Local Opaque p4.
Theorem gain_res k i t :
 (3<=k)%nat -> enables k i t ->
 let g:=N.of_nat (countM k i (2+t)+3) in
 rN g=3%nat /\ 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g<=64*p4 (upperP k).
Proof.
 intros K E g. destruct (lin3f14_gap.enabled_rem _ _ _ K E) as (Lo & Hi).
 pose proof (lin3e492_rem.rem_four k i (2+t) K
    ltac:(destruct E;unfold expOK,valOK in *;lia)) as Digit.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 destruct (lin3e722_place.gain_band _ _ R Lo) as (J & L & H & M).
 specialize (H ltac:(lia)). specialize (M (scale_four k K)).
 pose proof (paid_space (PK k) ltac:(pose proof (proj1 (proj1 R));lia)) as Sp.
 rewrite p4_eq in Sp. change (Pnx (PK k)) with (upperP k) in Sp.
 rewrite p4_eq. unfold g,countM,gainM.
 split;[|lia]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod.
 change (Z.of_N 4) with 4. change (Z.of_nat 3) with 3. lia.
Qed.
Lemma gain_big k i t : (3<=k)%nat -> enables k i t -> 12*p4 (PK k)+64<=Z.of_N (N.of_nat (countM k i (2+t)+3)).
Proof.
 intros K E. pose proof (proj1 (proj2 (gain_res k i t K E))) as G.
 pose proof (proj2 (lin3e707_token.large_scale k K)) as B. clear - G B. nia.
Qed.
End lin3v04_gain.

Module lin3v21_three.
Import lin3d28_dd.
Local Open Scope nat_scope.
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
End lin3v21_three.

Module lin3xm9_tail.
Import lin3e92_crossz lin3r_rules lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e92_inv lin3e83_law lin3h94_tail lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* Behind a refused merge the last gap stays wide, on either origin. *)
Theorem finish_merge o m l h t g R c :
 let ka:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 2*h+4<=cntA m o -> expOK i (2+t) -> (2^pK ka<=160*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z ->
 TrL ka a t g [] R (leftFrom ka a l) c ->
 exists os dst,c -[tm]->* dst /\ tailAt o m l os R dst /\
 lin3f11_walk.seriesW ka g t (lin3e705_end.tailSeedO o m+1) (lin3e705_end.turnsLeftO o m h) os.
Proof.
 intros ka a i N Ex P Cap Start. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)) as Pos.
 destruct (lin3h94_pass.trail_pass o m l h t g R c N Ex
   ltac:(change (S m+2) with ka;fold a i;lia) Cap ltac:(left;change (S m+2) with ka;fold a i;lia) Start)
   as (lean & os & dst & Run & End & Gap & Full).
 rewrite (Full ltac:(change (S m+2) with ka;fold a i;lia)) in Gap. exists os,dst. exact (conj Run (conj End Gap)).
Qed.
End lin3xm9_tail.

Module lin3h96_series.
Import lin3e137_cnt lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Lemma count_smallO o m : cntA m o<=P0K (S m+2).
Proof.
 pose proof (lin3e368_origin.list_length o m) as J. cbv zeta in J.
 unfold pK in J. destruct (Nat.even m);lia.
Qed.
(* the sizes that every reading behind a walk of u turns uses *)
Import lin3e20_zone lin3e93_sweep lin3e223_place.
Lemma scales k u : 3<=k -> 4<=u<=P0K k ->
 (N.to_nat 211<=P0K k /\ (256<=p4 (P0K k)<=p4 (PK k))%Z) /\ PK k=2*P0K k+2 /\ upperP k=4*PK k+8 /\ u*(PK k+3)<=P0K k*(2*P0K k+5) /\
 4*(PK k+3)<=u*(PK k+3) /\ 211*P0K k<=P0K k*P0K k /\ P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k /\
 lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256.
Proof.
 intros K (U4 & Ub). pose proof (lin3e707_token.large_scale k K) as Big. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 split;[exact Big|]. split;[exact PKe|]. split;[unfold upperP,Pnx;lia|].
 split;[rewrite PKe;pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub) as H;clear - H;lia|].
 split;[apply Nat.mul_le_mono_r;exact U4|]. split;[apply Nat.mul_le_mono_r;exact (proj1 Big)|]. split;[clear;lia|].
 unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear;lia.
Qed.
End lin3h96_series.

Module lin3xt6_core.
(* The register's pass over a trail whose head is a lean unit (lin3v21_tight.seriesT), and that unit's death end, for the registers of all routes at once. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_cost lin3e108_l1 lin3e20_zone lin3v21_tight lin3e714_reserve
 lin3f10_body lin3i03_meter lin3e331_unit.
Export lin3x04_series lin3f27_link.
Import lin3e216_room lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
(* A lean unit and a head shortened by falls have the same tail.
   Each displaced marker adds one step here and removes one at the rear. *)
Definition headed k G n t u extra (path:list run -> list run) :=
 exists pre ts tail,lin3f11_walk.seriesL k n t u pre /\ head_train k (PK k+1+extra) ts /\
  (forall R,path R=runsL k pre (tail R)) /\
  (forall R,den (tail R) 0inf=lin3d25_train.trainR (map N.to_nat ts)
    (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Lemma lean_head k G n t u os : seriesT k G n t u os ->
 headed k G n t u 0 (runsL k os).
Proof.
 intros (p & tt & pre & -> & _ & P & T & L).
 exists pre,(lin3e108_l1.leanGs p (PK k-p-1) tt++dtsN p),(runsL k [OLean p (PK k-p-1) tt G []]).
 rewrite Nat.add_0_r. split;[exact L|]. split;[apply lean_train;assumption|].
 split;[apply runsL_snoc|].
 intro R. cbn [runsL trailRuns]. unfold leanRuns.
 rewrite trailRuns_den,denA_some,markers,map_app,lin3d31_child.trainR_app,dts_dtsN. reflexivity.
Qed.
Theorem head_walk r k G n t u extra path x : x<=1 -> (1<=r)%Z -> 3<=k -> headed k G n t u extra path ->
 forall f q s,q+u*(PK k+3)+n+extra<=lin3e707_train.ceiling k+t+1 -> frontAt x r (p4 (PK k)) (facing f) q 2 s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ frontAt x r (p4 (PK k)) (facing b) w 2 d /\
  w+2+t=q+u*(PK k+3)+n+extra /\
  (forall R,den (path R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros X01 R0 K (pre & ts & tail & L & T & Path & Den) f q s C F b.
 destruct (words_walk x r k _ _ _ _ X01 R0 K L f q s ltac:(unfold PK in *;lia) F) as (d & w & obj & len & St & A & W & I & Eq). fold b in A.
 pose proof (facing_lag b x) as Lg.
 destruct (head_read_r r k (fK (facing b)) (headDigit (facing b) x) (lag (facing b) x+w) d (PK k+1+extra) ts
   R0 K (facing_kind b) ltac:(lia) T A) as (e & V & P).
 rewrite <-Nat.add_assoc,!(Nat.add_assoc w) in P.
 exists e,(w+PK k+1+extra). do 2 eexists. split;[exact (StepM_trans _ _ _ _ _ _ _ St V)|].
 split;[exact P|]. split;[clear - I;lia|]. intro R. rewrite Path,Eq,Den. reflexivity.
Qed.
(* A lean head and the end of its word: the register stands behind the word. *)
Theorem head_close r k x f w0 t u n gl extra path d0 :
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k ->
 headed k gl n t u extra path -> 4<=u<=P0K k -> n<=P0K k -> extra<=PK k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 exists obj len w e,StepM d0 obj len e /\
  frontAt x (r+1) (p4 (upperP k)) (past (lastSide f u)) w (lin3e105_skel.rN gl) e /\
  w+t=w0+u*(PK k+3)+n+extra /\ (forall R,den (path R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 (R0 & Rc) K H (U4 & Ub) Tb Ex T8 (W0l & W0h) Gl D0.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 destruct (head_walk r k gl n _ u extra _ x X01 R0 K H f w0 d0 ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *. pose proof (facing_lag b x) as Lg.
 pose proof (small_cost (P0K k) (lag (facing b) x+w1) ltac:(lia) ltac:(change (lag (facing b) x+w1<=lin3e707_train.ceiling k);lia)).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (close_gap (r+1) (p4 (upperP k)) x b w1 d1 gl X01 ltac:(lia) ltac:(lia) ltac:(lia)) as (d2 & E2 & Mf).
 { apply (lift_reserve r (p4 (PK k)));[lia|lia|lia|exact Ph]. }
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (lin3f79_train.obj_long _ [] _ _ _ (lin3f79_train.train_nil _) E2)) as Run.
 do 2 eexists. exists (w1+2),d2. split;[exact Run|]. split;[exact Mf|]. split;[exact W0|].
 intros R. cbv beta. rewrite lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
End lin3xt6_core.

Module lin3xw2_fold.
(* The two contacts on the first blank. KE starts at residue zero.
   K1 can wake at either even residue. *)
Import lin3d25_train lin3w58_desc lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xw2_touch lin3xw2_tail.
Local Open Scope nat_scope.
(* i counts the markers between the first contact and refreezing.
   For i=0 the first blank was already the gap X. *)
Definition rung_marks w i (X:N) : list N :=
  match i with O => [] | S j => hsL w j ++ [X] end.

Lemma rung_behind w P e i g Y r :
  Z.to_nat (gapYn w P (N.to_nat e)) = N.to_nat Y ->
  lnxt w P (N.to_nat e) (N.to_nat g) i r =
  tailO (rung_marks w i (3*e+20)) w Y P g r.
Proof.
  intro E. destruct i as [|j]; cbn [lnxt rung_marks]; unfold tailO.
  - unfold lend. cbn [List.map trainR]. rewrite E. reflexivity.
  - rewrite lbeh_train, List.map_app, lin3d31_child.trainR_app.
    cbn [List.map trainR]. unfold tbeh. rewrite E.
    replace (N.to_nat (3*e+20)) with (3*N.to_nat e+20) by lia. reflexivity.
Qed.
End lin3xw2_fold.
