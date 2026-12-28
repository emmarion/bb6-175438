(* 78 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e38_fin e39_to_e311_floor
 e39_to_w48_pow e481_to_e597_fixed e481_to_xu7_next e482_to_e575_prices e494_to_h10_route e508_to_e510_size e516_to_e581_gate e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h15_e504_hist.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3e374_dates lin3e499_align lin3e504_age lin3e259_trail lin3e257_measured lin3e257_exit
 lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Definition due ka Q := remB ka irr 2 Q.
Definition old ka Q j := aged ka j (due ka (Q-S j)).
Lemma due_step ka Q : (4<=ka)%nat ->
 due ka (S Q)=lam2*due ka Q+kap2K ka.
Proof.
 pose proof origin_range as OR_.
 intro K. unfold due,remB.
 destruct (dated_indices (S Q)) as (A & B). destruct (dated_indices Q) as (C & D).
 replace (indexB irr 2 (S Q)) with (indexB irr 2 Q+8)%nat by lia.
 replace (waitB irr 2 (S Q)) with (S (S (waitB irr 2 Q))) by lia.
 apply row_value;[exact K|]. rewrite C,D. unfold expOK. lia.
Qed.
Lemma due_mass ka j Q : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (due ka (j+Q))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction j as [|j IH].
 - change (vL lam2 (kap2K ka) (due ka Q)=1*vL lam2 (kap2K ka) (due ka Q)). lia.
 - rewrite Nat.add_succ_l,due_step by exact K.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite <-Z.mul_assoc,<-IH. unfold vL,lam2. lia.
Qed.
Lemma show_mass ka Q j : (4<=ka)%nat -> (j<Q)%nat ->
 muL lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka (Q-1))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite aged_mass.
 replace (Q-1)%nat with (j+(Q-S j))%nat by lia.
 rewrite due_mass by exact K. rewrite !Z.mul_assoc. f_equal. apply Z.mul_comm.
Qed.
Theorem written_value ka Q j :
 (4<=ka)%nat -> (j<Q)%nat ->
 trailAt (lowD ka 3) (due ka Q) j=old ka Q j.
Proof.
 intros K J.
 change (exitR lam2 (kap2K ka) ((due ka Q-kap2K ka)/lam2) j=old ka Q j).
 replace ((due ka Q-kap2K ka)/lam2) with (due ka (Q-1)).
 2:{ symmetry. apply exact_quotient;[unfold lam2;lia|].
     pose proof (due_step ka (Q-1) K) as T. replace (S (Q-1)) with Q in T by lia. lia. }
 unfold exitR. rewrite (show_mass ka Q j K J).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;unfold lam2;lia).
 apply exact_quotient;[unfold lam2;lia|]. unfold vL. lia.
Qed.
End Line.
End lin3h15_e504_hist.

Module lin3h15_e504_class.
Import Znumtheory lin3e504_age lin3e259_trail lin3e257_measured lin3h15_base lin3h15_e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition standard ka x := (x mod lin3e9_inv.mZ (ka+5)=lin3e38_k2.c2K ka)%Z.
Section Line.
Context {LINE_ : Line}.
Local Notation class_date := (@lin3h15_base.class_date LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition writes ka Q m := map (trailAt (lowD ka 3) (due ka Q)) (seq 0 m).
Theorem marker_class ka Q j :
 4<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof.
 intros K J. unfold standard. rewrite written_value by assumption.
 unfold old. rewrite aged_class by lia. unfold due. rewrite class_date by exact K. lia.
Qed.
Local Opaque lin3e38_k2.c2K.
End Line.
End lin3h15_e504_class.

Module lin3h15_e504_update.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e504_age lin3e259_trail lin3e257_measured lin3e34_tr lin3e8_arith lin3e9_unit lin3h15_base
 lin3h15_e504_hist lin3h15_e504_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma aged_scale ka j r :
 lin3e504_age.aged ka j (lin3e27_geo.lam2*r+lin3e38_k2.kap2K ka)=lin3e27_geo.lam2*lin3e504_age.aged ka j r+lin3e38_k2.kap2K ka.
Proof.
 induction j as [|j IH];[reflexivity|].
 change (lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j (lin3e27_geo.lam2*r+lin3e38_k2.kap2K ka)+4*lin3e38_k2.kap2K ka=
   lin3e27_geo.lam2*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j r+4*lin3e38_k2.kap2K ka)+lin3e38_k2.kap2K ka).
 rewrite IH. unfold lin3e27_geo.muL. ring.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Definition mark ka Q := trailAt (lowD ka 3) (due ka Q).
Lemma first_mark ka Q : (4<=ka)%nat -> mark ka (S Q) 0=due ka Q.
Proof.
 intro K. unfold mark. rewrite written_value by lia. unfold old.
 replace (S Q-1)%nat with Q by lia. reflexivity.
Qed.
Theorem advance_mark ka Q j :
 (4<=ka)%nat -> (j<Q)%nat ->
 mark ka (S Q) (S j)=4*mark ka (S Q) j-3*mark ka Q j.
Proof.
 intros K J. unfold mark. rewrite !written_value by lia. unfold old.
 replace (S Q-S (S j))%nat with (Q-S j)%nat by lia.
 replace (S Q-S j)%nat with (S (Q-S j)) by lia.
 rewrite (due_step ka (Q-S j) K),aged_scale.
 set (x:=due ka (Q-S j)).
 change (muL lam2*aged ka j x+4*kap2K ka=4*(lam2*aged ka j x+kap2K ka)-3*aged ka j x).
 unfold muL. ring.
Qed.
Lemma scan_marks ka Q t j m :
 (4<=ka)%nat -> (j+m<=Q)%nat ->
 trR t (mark ka (S Q) j) (map (gOut t) (map (mark ka Q) (seq j m)))=
 map (mark ka (S Q)) (seq j (S m)).
Proof.
 intros K. revert j. induction m as [|m IH];intros j J;[reflexivity|].
 cbn [seq map trR]. f_equal.
 replace (gOut t (mark ka Q j)+4*mark ka (S Q) j-t) with (mark ka (S Q) (S j))
   by (rewrite advance_mark by lia;unfold gOut;lia).
 apply (IH (S j));lia.
Qed.
Theorem rewrite_row ka Q m P : (4<=ka)%nat -> (m<=Q)%nat ->
 newL P (due ka Q) (writes ka Q m)=writes ka (S Q) (S m).
Proof.
 intros K M. pose proof (scan_marks ka Q (KR P) 0 m K M) as T.
 rewrite first_mark in T by exact K. exact T.
Qed.
Theorem drop_row ka Q m P : (4<=ka)%nat -> (m<=Q)%nat ->
 removelast (newL P (due ka Q) (writes ka Q m))=writes ka (S Q) m.
Proof.
 intros K M. rewrite rewrite_row by assumption. unfold writes.
 rewrite seq_S,map_app. apply removelast_last.
Qed.
End Line.
End lin3h15_e504_update.

Module lin3h15_e504_band.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e92_inv lin3e227_relay lin3e374_dates lin3e504_age lin3e498_band lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma two_rates j :
 1<=lin3e27_geo.muL lin3e27_geo.lam2^Z.of_nat j<=lin3e27_geo.lam2^Z.of_nat (j+j).
Proof.
 split.
 - pose proof (Z.pow_pos_nonneg (lin3e27_geo.muL lin3e27_geo.lam2) (Z.of_nat j) ltac:(unfold lin3e27_geo.muL,lin3e27_geo.lam2;lia) ltac:(lia)). lia.
 - replace (Z.of_nat (j+j)) with (2*Z.of_nat j) by lia.
   rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;unfold lin3e27_geo.muL,lin3e27_geo.lam2;lia.
Qed.
Lemma band_max ka r : lin3e498_band.highBand ka r -> r<=lin3e38_fin.M2K ka.
Proof.
 intros (_ & [_ H] & _). unfold lin3e38_fin.M2K. apply Z.div_le_lower_bound;[lia|].
 unfold lin3e38_fin.D02K,lin3e223_place.upperP in H. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Lemma due_band ka Q :
 (4<=ka)%nat -> (40+8*Q<=12*ka)%nat -> highBand ka (due ka Q).
Proof.
 pose proof origin_range as OR_.
 intros K H. unfold due,remB,balanceAt. apply early_band;[exact K| |].
 - destruct (dated_indices Q) as (E & F). unfold expOK. lia.
 - rewrite (proj1 (dated_indices Q)). lia.
Qed.
Local Opaque balanceAt.
Lemma aged_band ka Q j :
 (4<=ka)%nat -> (40+8*((j+j)+Q)<=12*ka)%nat ->
 highBand ka (aged ka j (due ka Q)).
Proof.
 intros K H. destruct (due_band ka Q K ltac:(lia)) as (L & [D _] & V).
 destruct (due_band ka (j+j+Q) K H) as (_ & [_ U] & _).
 assert (A:vL lam2 (kap2K ka) (due ka Q)<=vL lam2 (kap2K ka) (aged ka j (due ka Q))<=
   vL lam2 (kap2K ka) (due ka (j+j+Q))).
 { rewrite aged_mass,due_mass by exact K. destruct (two_rates j) as (P & R).
   split;[rewrite <-Z.mul_1_l at 1|];apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold highBand. unfold vL,lam2 in *. lia.
Qed.
End Line.
End lin3h15_e504_band.

Module lin3e504_band.
Local Open Scope nat_scope.
Notation due_band := (@lin3h15_e504_band.due_band false).
Notation band_max := lin3h15_e504_band.band_max.
End lin3e504_band.

Module lin3h15_e505_pay.
Import lin3e27_geo lin3e34_tr lin3e223_place lin3e38_k2 lin3e257_exit lin3e257_gate lin3e257_measured lin3e259_trail lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_update.
Local Open Scope Z_scope.
Local Opaque kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Definition exitPay ka Q m := outR (lowD ka 3) (due ka Q) m.
Theorem mark_out ka Q j : (4<=ka)%nat ->
 mark ka (S Q) j=exitPay ka Q j.
Proof.
 intro K. unfold mark,trailAt,exitPay. f_equal.
 change ((due ka (S Q)-kap2K ka)/lam2=due ka Q).
 apply exact_quotient;[unfold lam2;lia|]. rewrite due_step by exact K. lia.
Qed.
Lemma last_out ka Q m : (4<=ka)%nat -> (m<=Q)%nat ->
 last (newL (upperP ka) (due ka Q) (writes ka Q m)) 0=exitPay ka Q m.
Proof.
 intros K M. rewrite rewrite_row by assumption.
 unfold writes. rewrite seq_S,map_app. cbn [map]. rewrite last_last. exact (mark_out ka Q m K).
Qed.
Definition canLand ka Q m :=
 forall j, (j<=m)%nat -> lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N (exitPay ka Q j)).
End Line.
End lin3h15_e505_pay.

Module lin3h15_e505_step.
Import lin3e34_tr lin3e223_place lin3e38_fin lin3e257_budget lin3e257_measured lin3h15_base lin3h15_e504_hist lin3h15_e504_class.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition frame ka Q (v:fields) : lst :=
 let '(m,G,a,b):=v in (writes ka Q m,G,a,b).
Definition line ka Q v z := lvOf (upperP ka) (frame ka Q v)::z.
Definition fundsAt ka Q v := lin3e34_tr.GI (upperP ka) (M2K ka) (frame ka Q v).
Definition advance ka Q v := localNext (lowD ka 3) (due ka Q) v.
End Line.
End lin3h15_e505_step.

Module lin3e504_hist.
Local Open Scope nat_scope.
Notation due := (@lin3h15_e504_hist.due false).
Notation old := (@lin3h15_e504_hist.old false).
Notation due_step := (@lin3h15_e504_hist.due_step false).
Notation due_mass := (@lin3h15_e504_hist.due_mass false).
Notation written_value := (@lin3h15_e504_hist.written_value false).
End lin3e504_hist.

Module lin3e504_class.
Import Znumtheory lin3e502_date lin3e259_trail lin3e257_measured lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation writes := (@lin3h15_e504_class.writes false).
Notation standard := lin3h15_e504_class.standard.
Theorem marker_class ka Q j :
 4<=ka -> j<Q ->
 (standard ka (trailAt (lowD ka 3) (due ka Q) j) <-> first_date ka+S j<=Q).
Proof. exact (@lin3h15_e504_class.marker_class false ka Q j). Qed.
End lin3e504_class.

Module lin3e505_step.
Local Open Scope Z_scope.
Notation line := (@lin3h15_e505_step.line false).
Notation fundsAt := (@lin3h15_e505_step.fundsAt false).
Notation advance := (@lin3h15_e505_step.advance false).
End lin3e505_step.

Module lin3h15_e505_clock.
Import lin3e257_measured lin3e257_forget lin3e259_index lin3h15_base lin3h15_e504_hist lin3h15_e505_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ordinary Q v := lin3e257_forget.phaseR v=lin3e259_index.clockAt Q /\ lin3e257_forget.markers v=lin3e259_index.markerAt 2 Q.
Lemma old_enough Q v : ordinary Q v -> lin3e257_forget.markers v<=Q.
Proof.
 intros [_ E]. rewrite E. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (Q+1) 2). lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Lemma next_ordinary ka Q v : ordinary Q v -> ordinary (S Q) (advance ka Q v).
Proof.
 intros [A B]. pose proof (markers_at (lowD ka 3) (due ka Q) v 1) as L.
 pose proof (phase_at (lowD ka 3) (due ka Q) v 1) as F.
 rewrite A,B,marker_add,Nat.add_1_r in L. rewrite A in F.
 unfold clockAt in F. rewrite Nat.add_mod_idemp_l,Nat.add_1_r in F by lia.
 exact (conj F L).
Qed.
End Line.
End lin3h15_e505_clock.

Module lin3e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary false).
Notation old_enough := lin3h15_e505_clock.old_enough.
Notation ordinary := lin3h15_e505_clock.ordinary.
End lin3e505_clock.

Module lin3e503_high.
Import lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition exact_high ka d :=
 lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N d) /\ merge_test (upperP ka) (D02K ka) d.
End lin3e503_high.

Module lin3e503_class.
Import lin3e9_inv lin3e223_place lin3e38_k2 Znumtheory Zpow_facts lin3e38_fin lin3e498_band lin3e498_cross lin3e503_high lin3e522_pattern.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem cert_full ka d h k c :
 (3<=ka)%nat -> highBand ka d -> d mod mZ h=c ->
 highWindow ka h k c -> exact_high ka d.
Proof.
 intros K (B & Band & _) C (Wo & Win).
 set (P:=upperP ka).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[(clear;lia)|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 exact (class_tests P d
        (lv2_window ka h k c K Wo Win) V C).
Qed.
Theorem class_full ka d :
 (3<=ka)%nat -> highBand ka d -> d mod mZ (ka+5)=c2K ka -> exact_high ka d.
Proof.
 intros K B C. exact (cert_full ka d (ka+5) (ka+5) (c2K ka) K B C (lin3e38_win.paired2 ka K)).
Qed.
Local Open Scope nat_scope.
End lin3e503_class.

Module lin3h15_e505_turn.
Import lin3e503_direct lin3e223_place lin3e38_fin lin3e257_budget lin3h15_base lin3h15_e505_pay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition legacy ka Q (v:fields) :=
 let '(m,G,a,b):=v in
 (forall j, j<=m -> Q<first_date ka+j ->
   lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N (exitPay ka Q j))) /\
 match a with
 | None=>True
 | Some _=> Q<first_date ka+m -> merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 end.
End Line.
End lin3h15_e505_turn.

Module lin3h15_e505_survive.
Import lin3e503_direct lin3e223_place lin3e38_fin lin3e259_index lin3e505_clock lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e504_update
 lin3h15_e505_pay lin3h15_e505_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma present Q d : d<=Q -> (Q-d<=lin3e259_index.markerAt 2 Q <-> Q<=2*d+1).
Proof.
 intro H. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). unfold lin3e259_index.markerAt. lia.
Qed.
Lemma last_date Q G a b m :
 lin3h15_e505_clock.ordinary Q (m,G,a,b) ->
 (forall d, Q=2*d+1 <-> (exists g, a=Some g) /\ d=Q-m).
Proof.
 intros [P D] d. unfold lin3e257_forget.phaseR,lin3e259_index.clockAt in P. unfold lin3e257_forget.markers,lin3e259_index.markerAt in D.
 pose proof (Nat.div_mod Q 4 ltac:(lia)). pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)).
 destruct a as [g|],b;split.
 all: try (intros [[x E] F]; first [discriminate|lia]).
 all: intro Hs;try lia.
 all: split;[eauto|lia].
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Definition atAge ka Q d := aged ka (Q-d) (due ka d).
Definition oldTests ka Q :=
 forall d, d<first_date ka -> d<=Q<=2*d+1 ->
 lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N (atAge ka Q d)) /\
 (Q=2*d+1 -> merge_test (upperP ka) (D02K ka) (atAge ka Q d)).
Lemma written_exit ka Q j : 4<=ka -> j<=Q ->
 exitPay ka Q j=atAge ka Q (Q-j).
Proof.
 intros K J. rewrite <-mark_out by exact K. unfold mark. rewrite written_value by lia.
 unfold old,atAge. replace (Q-(Q-j)) with j by lia.
 replace (S Q-S j) with (Q-j) by lia. reflexivity.
Qed.
Theorem old_exact ka Q v : 4<=ka -> ordinary Q v ->
 (legacy ka Q v <-> oldTests ka Q).
Proof.
 destruct v as [[[m G] a] b]. intros K O.
 pose proof (old_enough Q _ O) as B. change (m<=Q) in B.
 pose proof (proj2 O) as L. change (m=markerAt 2 Q) in L.
 split.
 - intros [A R] d D [I J].
   assert (M:Q-d<=m) by (rewrite L;apply (proj2 (present Q d I));exact J).
   replace (atAge ka Q d) with (exitPay ka Q (Q-d)) by
     (rewrite written_exit by lia;replace (Q-(Q-d)) with d by lia;reflexivity).
   split;[apply A;lia|]. intro H.
   destruct (proj1 (last_date Q G a b m O d) H) as ([g E] & F).
   subst a. replace (Q-d) with m by lia. apply R. lia.
 - intros A. split.
   + intros j J T. rewrite written_exit by lia. assert (E:Q-j<=Q<=2*(Q-j)+1) by
      (split;[lia|apply (proj1 (present Q (Q-j) ltac:(lia)));lia]).
     exact (proj1 (A (Q-j) ltac:(lia) E)).
   + destruct a as [g|];[|exact I]. intro T. rewrite written_exit by lia.
     assert (Y:Q=2*(Q-m)+1) by
      (apply (proj2 (last_date Q G (Some g) b m O (Q-m)));split;[eauto|reflexivity]).
     exact (proj2 (A (Q-m) ltac:(lia) ltac:(lia)) Y).
Qed.
End Line.
End lin3h15_e505_survive.

Module lin3e495_res.
Import lin3e83_law lin3e92_inv lin3e224_balance lin3e224_class lin3e35_kap lin3e38_k2 lin3e35_hcr lin3e495_class lin3e492_rem lin3e482_bill lin3e482_price
 lin3e18_geo lin3e481_mod lin3e482_digits lin3e93_sweep.
Local Open Scope Z_scope.
Lemma slope_low ka w : (2*w<=P0K ka)%nat -> exists z,upperSlope ka=4+p4 w*z.
Proof.
 intro W. destruct (factor4 w (PK ka) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (2*PK ka+3+2) ltac:(unfold PK;lia)) as [b B].
 unfold upperSlope,lin3e16_child.FF. rewrite A,B.
 exists (2*b*(266863875*(128*(p4 w*a))-1046525)-1021*128*a). ring.
Qed.
Lemma const_low ka w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 3*CONK ka=828*p4 ka-249+p4 w*z.
Proof.
 intros K W. pose proof (CON_K ka K) as C.
 pose proof (P_u ka K) as P. rewrite <-p4_eq in P.
 destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [a A].
 destruct (factor4 w (S (2*PK ka+3)) ltac:(unfold PK;lia)) as [b B].
 destruct (factor4 w (S (2*PK ka+4)) ltac:(unfold PK;lia)) as [c D].
 rewrite A,B,D in C. exists (-48*a-8*b+2*c). lia.
Qed.
Lemma cr_low ka w : (2*w<=P0K ka)%nat ->
 exists z,crK ka=17170*p4 ka-1819+p4 w*z.
Proof.
 intro W. unfold crK,PbK. destruct (factor2 w (Z.of_nat (S (P0K ka))) ltac:(lia)) as [b B].
 rewrite p2_pow in B. rewrite B,<-p4_eq. exists (1020*b). lia.
Qed.
Lemma upper_sum x S C R a b c d M u y :
 15*x=107-1010*u-y+M*a -> S=4+M*b ->
 3*C=828*u-249+M*c -> R=17170*u-1819+M*d ->
 exists z,15*(4+C+267911425*x+1050633*R+S*(267911425*(255*x+R)))=
 -5960*u-115-273537564925*y+M*z.
Proof.
 intros E F G H. rewrite F.
 exists (5*c+273537564925*a+16090444995*d+
         15*b*267911425*(255*x+R)).
 ring_simplify. lia.
Qed.
Lemma upper_low ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 exists z,15*balanced ka (remT ka i (2+t))=
 -5960*p4 ka-115-273537564925*Yq ka i (2+t)+p4 w*z.
Proof.
 intros K W E.
 destruct (rem_digits ka i (2+t) w K W ltac:(lia)
  ltac:(unfold expOK;unfold shift_exp in E;lia)) as [a A].
 destruct (slope_low ka w W) as [b B].
 destruct (const_low ka w K W) as [c C].
 destruct (cr_low ka w W) as [d D].
 unfold balanced,upperBalance,upperBase. rewrite step_delta. unfold vv.
 exact (upper_sum _ _ _ _ _ _ _ _ _ _ _ A B C D).
Qed.
Definition upper_res ka i t w :=
 (adjust w*(5960*p4 ka+115+273537564925*Yq ka i (2+t))) mod p4 w.
Theorem upper_residue ka i t w :
 (3<=ka)%nat -> (2*w<=P0K ka)%nat -> 0<=shift_exp i t ->
 balanced ka (remT ka i (2+t)) mod p4 w=upper_res ka i t w.
Proof.
 intros K W E. destruct (upper_low _ _ _ _ K W E) as [z Z].
 rewrite (residue15 _ _ _ z Z). unfold upper_res. f_equal. ring.
Qed.
End lin3e495_res.

Module lin3h16_e507_bit.
Import lin3e27_geo lin3e38_k2 lin3e374_dates lin3e227_relay lin3e495_class lin3e495_res lin3e35_kap lin3e504_age lin3e93_sweep lin3h15_base
 lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Definition sizeZ ka := 184*((lin3e93_sweep.p4 ka-1)/3)+48.
Lemma size_value ka : (3<=ka)%nat -> Z.of_nat (lin3e223_place.upperP ka)=sizeZ ka.
Proof.
 intro K. unfold sizeZ. rewrite lin3e93_sweep.p4_eq. fold (lin3e83_law.uK ka). rewrite lin3e92_crossz.uK_l by lia.
 unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e35_kap.P0K. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Definition lowPay ka Q w := upper_res ka (20-3*lineOg+8*Q) (3-lineOg+2*Q) w.
Definition lowK ka w := lowPay ka 1 w-lam2*lowPay ka 0 w.
Definition lowAge ka d j w :=
 Nat.iter j (fun r=>muL lam2*r+4*lowK ka w) (lowPay ka d w).
Lemma due_mod ka Q w : (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 due ka Q mod p4 w=lowPay ka Q w.
Proof.
 pose proof origin_range as OR_.
 intros K B. unfold due,remB,balanceAt,lowPay. destruct (dated_indices Q) as (A & F).
 replace (indexB irr 2 Q) with (20-3*lineOg+8*Q)%nat by lia.
 replace (waitB irr 2 Q) with (3-lineOg+2*Q)%nat by lia.
 apply upper_residue;[lia|exact B|unfold shift_exp;lia].
Qed.
Local Opaque balanceAt.
Lemma k_mod ka w : (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 kap2K ka mod p4 w=lowK ka w mod p4 w.
Proof.
 intros K B. unfold lowK. rewrite <-!(due_mod ka _ w K B).
 rewrite Zminus_mod_idemp_l,<-Zminus_mod_idemp_r,Zmult_mod_idemp_r,Zminus_mod_idemp_r.
 rewrite (due_step ka 0 K). f_equal. ring.
Qed.
Theorem age_mod ka d j w : (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 aged ka j (due ka d) mod p4 w=lowAge ka d j w mod p4 w.
Proof.
 intros K B. induction j as [|j IH].
 - change (due ka d mod p4 w=lowPay ka d w mod p4 w).
   rewrite <-(due_mod ka d w K B). rewrite Zmod_mod. reflexivity.
 - change ((muL lam2*aged ka j (due ka d)+4*kap2K ka) mod p4 w=
     (muL lam2*lowAge ka d j w+4*lowK ka w) mod p4 w).
   rewrite Zplus_mod,<- (Zmult_mod_idemp_r (aged ka j (due ka d))),
      <-(Zmult_mod_idemp_r (kap2K ka)),IH,(k_mod ka w K B).
   rewrite !Zmult_mod_idemp_r,<-Zplus_mod. reflexivity.
Qed.
End Line.
End lin3h16_e507_bit.

Module lin3e507_bit.
Local Open Scope nat_scope.
Notation sizeZ := lin3h16_e507_bit.sizeZ.
Notation size_value := lin3h16_e507_bit.size_value.
End lin3e507_bit.

Module lin3h16_e507_bill.
Import lin3e20_zone lin3e28_cert lin3e223_place lin3e35_kap lin3e229_hit lin3e482_checkwin lin3e224_cross lin3e504_age lin3e507_bit lin3e93_sweep
 lin3h15_base lin3h15_e504_hist lin3h16_e507_bit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma hit_low P w b c u :
 (w<=P)%nat ->
 lin3e229_hit.hitY P b c u mod lin3e93_sweep.p4 w=(-15*Z.of_nat P-26-b-4*c) mod lin3e93_sweep.p4 w.
Proof.
 intro W. unfold lin3e229_hit.hitY. rewrite lin3e93_sweep.p4_eq.
 replace (4^Z.of_nat P) with (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w)
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 replace (4^(Z.of_nat P-Z.of_nat w)*4^Z.of_nat w*(32+128*(u-b))-15*Z.of_nat P-26-b-4*c)
   with ((-15*Z.of_nat P-26-b-4*c)+(4^(Z.of_nat P-Z.of_nat w)*(32+128*(u-b)))*4^Z.of_nat w)
   by ring.
 rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma combine_mod y a b x z m :
 a mod m=x mod m -> b mod m=z mod m ->
 (y-a-4*b) mod m=(y-x-4*z) mod m.
Proof.
 intros E F. rewrite Zminus_mod,(Zminus_mod y a),<-(Zmult_mod_idemp_r b),E,F.
 rewrite Zmult_mod_idemp_r,<-(Zminus_mod y x),<-Zminus_mod. reflexivity.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation age_mod := (@lin3h16_e507_bit.age_mod LINE_).
Definition charge ka d w :=
 (-15*sizeZ ka-26-lowAge ka d (S d) w-4*lowAge ka (S d) (S d) w) mod p4 w.
Definition realHit ka d u :=
 hitY (upperP ka) (aged ka (S d) (due ka d)) (aged ka (S d) (due ka (S d))) u.
Theorem charge_value ka d w u : (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 realHit ka d u mod p4 w=charge ka d w.
Proof.
 intros K W. unfold realHit,charge. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 rewrite size_value by lia. apply combine_mod;apply age_mod;assumption.
Qed.
Definition accepts ka d a h k :=
 wquick (Z.to_N (2*sizeZ ka+4)) a h k (Z.to_N (charge ka d (S h))).
Theorem charge_window ka d a h k u :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat -> 0<=realHit ka d u ->
 winC (qHigh ka) a h k (Z.to_N (realHit ka d u) mod 4^N.of_nat (S h))=accepts ka d a h k.
Proof.
 intros K H R. unfold accepts. rewrite numeric_width.
 assert (A:N.of_nat (qHigh ka)=Z.to_N (2*sizeZ ka+4)).
 { rewrite <-size_value by lia. unfold qHigh. lia. }
 rewrite A. f_equal. rewrite <-(charge_value ka d _ u K H),p4_eq.
 apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z,Z2N.id by exact R.
 rewrite Z2N.id;[reflexivity|apply Z.mod_pos_bound;apply Z.pow_pos_nonneg;lia].
Qed.
End Line.
End lin3h16_e507_bill.

Module lin3h16_e507_seq.
Import lin3e9_unit lin3e9_inv lin3e27_merge lin3e223_place lin3e227_upper lin3e257_budget lin3e38_sz lin3h15_base lin3h15_e505_pay lin3h15_e505_step.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition fee ka d :=
 let P:=upperP ka in let b:=exitPay ka (2*d+1) (S d) in let c:=exitPay ka (2*d+2) (S d) in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Definition phaseThree ka d G g :=
 advance ka (2*d+2) (advance ka (2*d+1) (S d,G,Some g,None)).
Theorem phase_fee ka d G g :
 exists f, phaseThree ka d G g=((S (S d)),(6*lin3e0_fastphi.LpF (upperP ka))%N,
    Some (fee ka d),Some f).
Proof.
 unfold phaseThree,advance. cbn [localNext]. eexists. reflexivity.
Qed.
End Line.
End lin3h16_e507_seq.

Module lin3h16_e512_turn.
Import lin3e223_place lin3h15_base lin3h15_e505_step lin3h16_e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque fee.
Definition startRow d G : lin3e257_budget.fields := (d,G,None,None).
Section Line.
Context {LINE_ : Line}.
Local Notation phase_fee := (@lin3h16_e507_seq.phase_fee LINE_).
Definition lastRow ka d G :=
 advance ka (2*d+2) (advance ka (2*d+1) (advance ka (2*d) (startRow d G))).
Definition far ka d G :=
 match snd (lastRow ka d G) with Some f=>f | None=>0%N end.
Lemma last_shape ka d G :
 lastRow ka d G=(S (S d),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka d),Some (far ka d G)).
Proof.
 assert (B:exists g, advance ka (2*d) (startRow d G)=
    (S d,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some g,None)) by (eexists;reflexivity).
 destruct B as [g E]. unfold far,lastRow. rewrite E.
 destruct (phase_fee ka d (6*lin3e0_fastphi.LpF (upperP ka))%N g) as [f F].
 unfold phaseThree in F. rewrite F. reflexivity.
Qed.
End Line.
End lin3h16_e512_turn.

Module lin3e507_bill.
Local Open Scope nat_scope.
Notation charge := (@lin3h16_e507_bill.charge false).
Notation realHit := (@lin3h16_e507_bill.realHit false).
Notation charge_value := (@lin3h16_e507_bill.charge_value false).
Notation accepts := (@lin3h16_e507_bill.accepts false).
Notation charge_window := (@lin3h16_e507_bill.charge_window false).
Notation hit_low := lin3h16_e507_bill.hit_low.
End lin3e507_bill.

Module lin3h16_e511_rem.
Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e508_size lin3e495_res lin3e495_class lin3e227_relay lin3e374_dates lin3e504_age lin3e93_sweep
 lin3h15_base lin3h15_e504_hist lin3h16_e511_scale.
Local Open Scope Z_scope.
Local Opaque kap2K.
Definition fixedFee ka := 5960*lin3e93_sweep.p4 ka+115.
Lemma subtraction u v f g a b p :
 15*u= -f-g+p*a -> 15*(lin3e27_geo.lam2*u+v)= -f-lin3e27_geo.lam2*g+p*b ->
 15*v=(lin3e27_geo.lam2-1)*f+p*(b-lin3e27_geo.lam2*a).
Proof. unfold lin3e27_geo.lam2. intros A B. ring_simplify in B. ring_simplify. lia. Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Definition comp ka d j := (87+30*p4 ka)*weight d j.
Lemma pay_base ka d w :
 (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*due ka d= -fixedFee ka-comp ka d 0+p4 w*z.
Proof.
 pose proof origin_range as OR_.
 intros K B. unfold due,remB,balanceAt. destruct (dated_indices d) as [I J].
 replace (indexB irr 2 d) with (20-3*lineOg+8*d)%nat by lia.
 replace (waitB irr 2 d) with (3-lineOg+2*d)%nat by lia.
 destruct (upper_low ka (20-3*lineOg+8*d) (3-lineOg+2*d) w ltac:(lia) B ltac:(unfold shift_exp;lia)) as [z E].
 rewrite (splitY ka (20-3*lineOg+8*d) (10-lineOg+4*d) (2+(3-lineOg+2*d)) ltac:(clear - OR_;lia) ltac:(clear - OR_;lia)) in E.
 exists z. unfold fixedFee,comp,weight. change (muL lam2^Z.of_nat 0) with 1.
 replace (2+(3-lineOg+2*d))%nat with (5-lineOg+2*d)%nat in * by lia.
 rewrite E. ring.
Qed.
Lemma double_rate ka : comp ka 1 0=lam2*comp ka 0 0.
Proof.
 pose proof origin_range as [OR1 _]. unfold comp,weight. assert (C:(lineOg=0 \/ lineOg=1)%nat) by lia. destruct C as [C|C];rewrite C;[change (factorY (10-0+4*1) (5-0+2*1)) with (lam2*factorY (10-0+4*0) (5-0+2*0))|change (factorY (10-1+4*1) (5-1+2*1)) with (lam2*factorY (10-1+4*0) (5-1+2*0))];ring.
Qed.
Lemma fee_mod ka w : (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z, 15*kap2K ka=(lam2-1)*fixedFee ka+p4 w*z.
Proof.
 intros K B. destruct (pay_base ka 0 w K B) as [a A].
 destruct (pay_base ka 1 w K B) as [b F].
 rewrite double_rate,(due_step ka 0 K) in F. exists (b-lam2*a).
 exact (subtraction _ _ _ _ _ _ _ A F).
Qed.
Theorem paid_low ka d j w :
 (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*aged ka j (due ka d)= -fixedFee ka-comp ka d j+p4 w*z.
Proof.
 intros K B. destruct (fee_mod ka w K B) as [a A].
 induction j as [|j IH];[exact (pay_base ka d w K B)|].
 destruct IH as [z E]. exists (muL lam2*z+4*a).
 change (15*(muL lam2*aged ka j (due ka d)+4*kap2K ka)=
    -fixedFee ka-comp ka d (S j)+p4 w*(muL lam2*z+4*a)).
 assert (H:comp ka d (S j)=muL lam2*comp ka d j)
   by (unfold comp,weight;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 rewrite H. unfold muL,lam2 in *. ring_simplify in A. ring_simplify. lia.
Qed.
End Line.
End lin3h16_e511_rem.

Module lin3e511_rem.
Local Open Scope nat_scope.
Notation comp := (@lin3h16_e511_rem.comp false).
Notation pay_base := (@lin3h16_e511_rem.pay_base false).
Notation fee_mod := (@lin3h16_e511_rem.fee_mod false).
Notation paid_low := (@lin3h16_e511_rem.paid_low false).
Notation fixedFee := lin3h16_e511_rem.fixedFee.
End lin3e511_rem.

Module lin3h15_e506_prefix.
Import lin3e503_direct lin3e223_place lin3e38_fin lin3h15_base lin3h15_e504_ok lin3h15_e505_survive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition paymentChecks ka :=
 let T:=first_date ka in
 forall d, d<T ->
 (forall Q, d<=Q<=2*d+1 -> lin3e15_ucls.LandG lin3e15_inst.ucfz (upperP ka) (Z.to_N (atAge ka Q d))) /\
 merge_test (upperP ka) (D02K ka) (atAge ka (2*d+1) d).
Theorem payments_iff ka :
 paymentChecks ka <-> forall Q, Q<clean ka -> oldTests ka Q.
Proof.
 unfold paymentChecks,clean. split.
 - intros A Q H d D B. destruct (A d D) as (P & M).
   split;[exact (P Q B)|intros ->;exact M].
 - intros A d H. split.
   + intros Q W. exact (proj1 (A Q ltac:(lia) d H W)).
   + exact (proj2 (A (2*d+1) ltac:(lia) d H ltac:(lia)) eq_refl).
Qed.
End Line.
End lin3h15_e506_prefix.

Module lin3x03_pay.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e511_top lin3e83_law lin3e92_crossz lin3e504_age lin3e9_inv lin3e20_zone lin3e223_place
 lin3e481_width lin3e493_match lin3e511_rem lin3e35_hcr lin3e498_cross lin3e511_win lin3e511_test lin3e516_checkwin lin3e93_sweep lin3e503_class
 lin3e503_high lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e506_prefix lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Lemma upper_level ka : (3<=ka)%nat -> 3*Z.of_nat (lin3e223_place.upperP ka)=184*lin3e93_sweep.p4 ka-40.
Proof.
 intro K. pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)). rewrite <-lin3e93_sweep.p4_eq in H.
 unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e35_kap.P0K. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Lemma small_upper ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let r:=widthR (spanT d) in let h:=(ka+r-1)%nat in
 exists x:N, 15*Z.of_N x=baseA d j+p4 ka*baseB d j /\
 4*Z.of_N x+4<p4 h /\ (x mod 256=128)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h).
Proof.
 pose proof origin_range as OR_.
 intros K J r h. destruct (weight_shape d j) as [A B]. destruct (weight_bound d j J) as [B0 U]. assert (D:(18<=spanT d)%nat) by (unfold spanT;lia).
 destruct (marker_number 6 9 640 3200 (spanT d) ka (widthR (spanT d)) (weight d j) eq_refl ltac:(unfold widthR;lia) (room_t (spanT d) D) A B ltac:(lia)) as (x & E & X & M & O).
 exists x. split;[exact E|]. split;[fold r h in X;clear - X;lia|]. exact (conj (M 4%nat ltac:(clear - D;lia)) O).
Qed.
Lemma upper_room ka d : (spanT d<=ka)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in let P:=upperP ka in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=P)%nat /\
 (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N.
Proof.
 pose proof origin_range as OR_.
 intros D h P. assert (K:(18<=ka)%nat) by (unfold spanT in *;lia).
 split.
 - pose proof (pK_big ka ltac:(lia)). unfold P,upperP,Pnx,PK,pK,h,widthR in *. lia.
 - pose proof (upper_level ka ltac:(lia)) as E. fold P in E.
   pose proof (quad_le (ka+5) h ltac:(unfold h,widthR;lia)) as V.
   rewrite quad_plus in V. change (p4 5) with 1024 in V.
   pose proof (quad_pos ka). rewrite <-(radix_Z h) in V. lia.
Qed.
Theorem upper_residue_price ka d j h x :
 (4<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=baseA d j+p4 ka*baseB d j ->
 aged ka j (due ka d) mod mZ h=
 (-3*Z.of_nat (upperP ka)-5-Z.of_N x) mod mZ h.
Proof.
 intros K W A. destruct (paid_low ka d j (S h) K W) as [z E].
 pose proof (upper_level ka ltac:(lia)) as L.
 rewrite (p4_eq (S h)) in E. fold (mZ h) in E.
 unfold fixedFee,comp in E. unfold baseA,baseB in A.
 apply (cancel15 _ _ _ (-z)).
 ring_simplify in E. ring_simplify in A. ring_simplify. nia.
Qed.
Theorem full_window ka d j :
 (spanT d<=ka)%nat -> (j<=S d)%nat ->
 let h:=(ka+widthR (spanT d)-1)%nat in
 highWindow ka h h (aged ka j (due ka d) mod mZ h).
Proof.
 pose proof origin_range as OR_.
 intros D J h.
 assert (K:(4<=ka)%nat) by (unfold spanT in *;lia).
 destruct (upper_room ka d D) as ((H & W & P) & G). fold h in H,W,P,G.
 destruct (small_upper ka d j D J) as (x & A & X & F & O). fold h in X,O.
 rewrite (upper_residue_price ka d j h x K W A).
 assert (B:(4*x+4<4^N.of_nat h)%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,radix_Z. exact X. }
 split.
 - apply (landing_upper (upperP ka) h _ x ltac:(lia) G);try assumption.
   + rewrite mod_mZ_4. pose proof (N.div_mod x 256 ltac:(lia)) as L. rewrite F in L.
     unfold upperP,Pnx. clear - L. rewrite Z.mod_eq by lia.
     generalize (PK ka). intro n. lia.
   + replace (-3*Z.of_nat (upperP ka)-5-Z.of_N x) with (-3*Z.of_nat (upperP ka)-9+4-Z.of_N x) by ring.
     exact (mark_value (upperP ka) 4 h x (lin3e38_sz.regP2 ka ltac:(clear - K;lia)) ltac:(clear - H P;lia) ltac:(clear;lia) ltac:(clear - X;lia)).
   + clear - B. lia.
 - replace (-3*Z.of_nat (upperP ka)-5-Z.of_N x) with (-3*Z.of_nat (upperP ka)-4-Z.of_N 1-Z.of_N x) by ring.
   change (lin3e38_fin.D02K ka) with (12*Z.of_nat (upperP ka)+16). rewrite (mark_debit _ 1 h x eq_refl X).
   exact (follow_merge _ _ 1 _ h h x follows_upper eq_refl ltac:(cbn;clear - H;lia) P G B F O).
Qed.
Theorem paid_age ka d j : (spanT d<=ka)%nat -> (j<=S d)%nat ->
 exact_high ka (aged ka j (due ka d)).
Proof.
 pose proof origin_range as OR_.
 intros D J. pose proof (full_window ka d j D J) as W.
 unfold spanT in D. refine (cert_full ka _ _ _ _ ltac:(lia) _ eq_refl W).
 apply aged_band;lia.
Qed.
Theorem line_payments ka : (18<=ka)%nat -> (irr=false -> 20<=ka)%nat -> paymentChecks ka.
Proof.
 intros K0 K1 d D. unfold first_date,lin3h05_origin.first_dateO in D.
 assert (L:(spanT d<=ka)%nat).
 { unfold spanT,lineOg. pose proof (Nat.Div0.mul_div_le (2*lin3e368_origin.origin irr+(ka-12)) 8). destruct irr;cbn [lin3e368_origin.origin] in *;lia. }
 split.
 - intros Q H. exact (proj1 (paid_age ka d (Q-d) L ltac:(lia))).
 - exact (proj2 (paid_age ka d (2*d+1-d) L ltac:(lia))).
Qed.
End Line.
Theorem origin_payments ka : @paymentChecks true ka.
Proof.
 destruct (le_dec 18 ka) as [K|K];[apply line_payments;[exact K|discriminate]|].
 intros d D. exfalso. rewrite (@mature_first true ka ltac:(right;lia) ltac:(lia)) in D. lia.
Qed.
Theorem every_payments {LINE_:Line} ka : (4<=ka)%nat -> paymentChecks ka.
Proof.
 intro K. destruct LINE_ eqn:E;[exact (origin_payments ka)|].
 destruct (le_dec 20 ka) as [T|T];[exact (@line_payments false ka ltac:(lia) (fun _=>T))|].
 intros d D. exfalso. rewrite (@mature_first false ka (or_introl eq_refl) ltac:(lia)) in D. lia.
Qed.
End lin3x03_pay.

Module lin3e511_price.
Local Open Scope nat_scope.
Notation upper_level := lin3x03_pay.upper_level.
End lin3e511_price.

Module lin3h16_e512_hit.
Import lin3e35_kap lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e511_price
 lin3e507_bill lin3e93_sweep lin3h15_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e511_rem.
Local Open Scope Z_scope.
Lemma combine_hit P U W b c m z t :
 3*P=184*U-40 ->
 15*b= -(5960*U+115)-(87+30*U)*W+m*z ->
 15*c= -(5960*U+115)-lin3e27_geo.lam2*((87+30*U)*W)+m*t ->
 15*(-15*P-26-b-4*c)=3185+87*((1+4*lin3e27_geo.lam2)*W)+
 U*(16000+30*((1+4*lin3e27_geo.lam2)*W))+m*(-z-4*t).
Proof.
 unfold lin3e27_geo.lam2. intros L B C. ring_simplify in B. ring_simplify in C. ring_simplify. lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation charge_value := (@lin3h16_e507_bill.charge_value LINE_).
Local Notation paid_low := (@lin3h16_e511_rem.paid_low LINE_).
Definition raised d := (1+4*lam2)*weight d (S d).
Definition carryA d := 3185+87*raised d.
Definition carryB d := 16000+30*raised d.
Definition height d := (widthR (spanT d)+24)%nat.
Lemma factor_next d :
 factorY (10-lineOg+4*S d) (5-lineOg+2*S d)=lam2*factorY (10-lineOg+4*d) (5-lineOg+2*d).
Proof.
 pose proof origin_range as OR_.
 unfold factorY.
 replace (5-lineOg+2*S d-2)%nat with (2+(5-lineOg+2*d-2))%nat by lia.
 replace (2*(10-lineOg+4*S d)+5)%nat with (8+(2*(10-lineOg+4*d)+5))%nat by lia.
 rewrite (quad_plus 8),Nat2Z.inj_add,Z.pow_add_r by lia.
 change (1021^Z.of_nat 2) with 1042441. change (p4 8) with 65536. unfold lam2. ring.
Qed.
Lemma comp_next ka d j : comp ka (S d) j=lam2*comp ka d j.
Proof. unfold comp,weight. rewrite factor_next. ring. Qed.
Theorem carry_residue ka d w y :
 (4<=ka)%nat -> (2*w<=P0K ka)%nat ->
 15*y=carryA d+p4 ka*carryB d ->
 charge ka d w=y mod p4 w.
Proof.
 intros K W Y.
 destruct (paid_low ka d (S d) w K W) as [z B].
 destruct (paid_low ka (S d) (S d) w K W) as [t C]. rewrite comp_next in C.
 pose proof (combine_hit _ _ (weight d (S d)) _ _ _ _ _ (upper_level ka ltac:(lia)) B C) as H.
 fold (raised d) (carryA d) (carryB d) in H.
 rewrite <-Y in H. rewrite <-(charge_value ka d w 0 K W).
 unfold realHit. rewrite hit_low by (unfold upperP,Pnx,PK;lia).
 destruct w as [|w].
 - change (p4 0) with 1. rewrite !Z.mod_1_r. reflexivity.
 - rewrite p4_eq. apply (cancel15 _ _ _ (z+4*t)).
   rewrite p4_eq in H. unfold mZ. ring_simplify in H. ring_simplify. lia.
Qed.
End Line.
End lin3h16_e512_hit.

Module lin3h16_e512_size.
Import lin3e27_geo lin3e508_dist lin3e93_sweep lin3h15_base lin3h16_e511_scale lin3h16_e512_hit.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation weight_bound := (@lin3h16_e511_scale.weight_bound LINE_).
Lemma carry_room d :
 3185<=carryA d /\ 32*carryA d<=p4 (height d) /\
 16000<=carryB d /\ 32*carryB d<=p4 (height d).
Proof.
 destruct (weight_bound d (S d) ltac:(lia)).
 unfold height,carryA,carryB,raised,lam2. rewrite quad_plus. change (p4 24) with 281474976710656. lia.
Qed.
End Line.
End lin3h16_e512_size.

Module lin3h16_e512_words.
Import lin3e27_geo lin3e508_dist lin3e510_size lin3s7_blk lin3e510_spans lin3e93_sweep lin3h15_base lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation weight_shape := (@lin3h16_e511_scale.weight_shape LINE_).
Local Notation carry_room := (@lin3h16_e512_size.carry_room LINE_).
Lemma carry_first d : exists z, carryA d=3185+p4 (spanT d)*z.
Proof.
 destruct (weight_shape d (S d)) as [_ [v E]].
 exists (87*(1+4*lam2)*v). unfold carryA,raised. rewrite E. ring.
Qed.
Lemma carry_any ka d y :
 (7<=ka)%nat -> 240*Z.of_nat (height d)<=p4 (Nat.min (spanT d) ka) ->
 15*Z.of_N y=carryA d+p4 ka*carryB d ->
 let h:=(ka+height d-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 1024=256)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-12) h).
Proof.
 intros K V E h M a U. destruct (carry_first d) as [b D]. destruct (carry_room d) as (C & L & _). pose proof origin_range as OR_.
 set (t:=Nat.min (spanT d) ka) in *. assert (T:(7<=t /\ t<=ka /\ t<=spanT d)%nat) by (unfold t,spanT;(clear - K OR_;lia)).
 destruct (two_words 7 t ka (height d) 3185 1 12 (carryA d) (carryB d) y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold height,widthR;(clear - T;lia)) V) as (Low & W);
   [exists (p4 (spanT d-t)*b);rewrite D;replace (spanT d) with (t+(spanT d-t))%nat at 1 by (clear - T;lia);rewrite quad_plus;ring
   |intros [v F];unfold carryA in F;clear - F;lia|clear - C;lia|clear - L C;lia|exact E|exact U|].
 split;[exact (proj1 (Low 1%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 5%nat 0%N ltac:(lia)))|exact W].
Qed.
End Line.
End lin3h16_e512_words.

Module lin3h16_e512_guard.
Import lin3h15_base lin3h16_e512_hit.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Definition witness ka d := (ka+height d-1)%nat.
End Line.
End lin3h16_e512_guard.

Module lin3h16_e512_range.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e505_pay.
Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma age_more ka j x :
 lin3e504_age.aged ka (S j) x=lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j x+4*lin3e38_k2.kap2K ka.
Proof. reflexivity. Qed.
Section Line.
Context {LINE_ : Line}.
Definition payout ka d := exitPay ka (2*d+3) (S (S d)).
Local Opaque aged.
End Line.
End lin3h16_e512_range.

Module lin3h17_e512_turn.
Import lin3e223_place lin3e257_div lin3h16_e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque token fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition refund ka d := (Z.to_N (token (upperP ka) (payout ka d) (fee ka d))-2)%N.
Lemma restart_fields ka d G :
 advance ka (2*d+3) (lastRow ka d G)=startRow (S (S d)) (refund ka d).
Proof. rewrite last_shape. unfold refund,payout,exitPay. reflexivity. Qed.
End Line.
End lin3h17_e512_turn.

Module lin3e512_turn.
Local Open Scope nat_scope.
Notation refund := (@lin3h17_e512_turn.refund false).
Notation restart_fields := (@lin3h17_e512_turn.restart_fields false).
Notation lastRow := (@lin3h16_e512_turn.lastRow false).
Notation last_shape := (@lin3h16_e512_turn.last_shape false).
Notation startRow := lin3h16_e512_turn.startRow.
Definition refreshed m v := lin3h16_e512_turn.startRow m (N.of_nat (v-2)).
End lin3e512_turn.

Module lin3h15_e525_root.
Import lin3e20_zone lin3e223_place lin3e255_tick lin3e257_gate lin3e257_budget lin3e525_tick lin3h15_base lin3h15_e505_pay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition call ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
   (exists i j k, enough (root ka i j k) u g gf) /\
   Rise (Pnx (upperP ka)) (further (upperP ka) u g gf) z z'
 | _,_=>z'=z
 end.
End Line.
End lin3h15_e525_root.

Module lin3h15_e525_plan.
Import lin3e374_dates lin3e227_relay lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Fixpoint calls ka Q q v z w z' : Prop :=
 match q with
 | O=>v=w /\ z=z'
 | S p=>exists t, call ka Q v z t /\ calls ka (S Q) p (advance ka Q v) t w z'
 end.
Lemma amount_at ka Q :
 due ka Q=balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q).
Proof.
 pose proof origin_range as OR_.
 unfold due,remB. destruct (dated_indices Q) as [E F].
 rewrite E,F. f_equal;lia.
Qed.
End Line.
End lin3h15_e525_plan.

Module lin3e505_pay.
Local Open Scope nat_scope.
Notation exitPay := (@lin3h15_e505_pay.exitPay false).
Notation mark_out := (@lin3h15_e505_pay.mark_out false).
Notation last_out := (@lin3h15_e505_pay.last_out false).
End lin3e505_pay.

Module lin3e504_update.
Local Open Scope nat_scope.
Notation mark := (@lin3h15_e504_update.mark false).
Notation rewrite_row := (@lin3h15_e504_update.rewrite_row false).
Notation drop_row := (@lin3h15_e504_update.drop_row false).
End lin3e504_update.

Module lin3h15_e504_train.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Lemma adjacent ka Q j : (4<=ka)%nat -> (S j<Q)%nat ->
 lam2*vL lam2 (kap2K ka) (old ka Q (S j))=
 muL lam2*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite !aged_mass,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (Q-S j)%nat with (S (Q-S(S j)))%nat by lia.
 rewrite (due_step ka (Q-S(S j)) K).
 generalize (due ka (Q-S(S j))) (kap2K ka) (muL lam2 ^ Z.of_nat j).
 intros x k b. unfold vL. ring.
Qed.
End Line.
End lin3h15_e504_train.

Module lin3h17_e546_order.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e504_train.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation adjacent := (@lin3h15_e504_train.adjacent LINE_).
Lemma due_floor ka Q : (4<=ka)%nat ->
 due ka 0<=due ka Q /\ 0<=vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction Q as [|Q [H J]].
 - pose proof (due_band ka 0 K ltac:(lia)) as (_ & _ & V). split;[lia|exact V].
 - rewrite due_step by assumption. unfold vL,lam2 in *. lia.
Qed.
Lemma older_floor ka Q j : (4<=ka)%nat ->
 due ka 0<=old ka Q j /\ 0<=vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intro K. unfold old. destruct (due_floor ka (Q-S j) K) as [X Y].
 pose proof (proj1 (two_rates j)) as D.
 assert (M:vL lam2 (kap2K ka) (due ka (Q-S j))<=
     vL lam2 (kap2K ka) (aged ka j (due ka (Q-S j)))).
 { rewrite aged_mass,<-Z.mul_1_l at 1. apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold vL,lam2 in *. lia.
Qed.
Lemma older_index ka Q j m :
 (4<=ka)%nat -> (j<=m<Q)%nat -> old ka Q j<=old ka Q m.
Proof.
 intros K [L H]. induction L as [|m L IH];[lia|].
 pose proof (adjacent ka Q m K H) as E.
 pose proof (proj2 (older_floor ka Q m K)).
 specialize (IH ltac:(lia)). unfold vL,muL,lam2 in *. lia.
Qed.
Lemma later_index ka Q j :
 (4<=ka)%nat -> (j<Q)%nat -> old ka Q j<=old ka (S Q) j.
Proof.
 intros K H. unfold old.
 assert (L:vL lam2 (kap2K ka) (due ka (Q-S j))<=vL lam2 (kap2K ka) (due ka (S Q-S j))).
 { replace (S Q-S j)%nat with (S (Q-S j)) by lia.
   rewrite due_step by exact K. pose proof (proj2 (due_floor ka (Q-S j) K)).
   unfold vL,lam2 in *. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (muL lam2^Z.of_nat j)
   ltac:(pose proof (proj1 (two_rates j));lia) L) as E.
 rewrite <-!aged_mass in E. unfold vL,lam2 in E. lia.
Qed.
End Line.
End lin3h17_e546_order.

Module lin3h17_e546_band.
Import lin3e34_tr lin3e223_place lin3e38_fin lin3e257_measured lin3e27_geo lin3e38_k2 lin3e498_band lin3e259_trail lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_band lin3h17_e546_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation show_mass := (@lin3h15_e504_hist.show_mass LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation older_floor := (@lin3h17_e546_order.older_floor LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Definition fitsLast ka Q m := old ka (S Q) m<=M2K ka.
Lemma basic_band ka Q j :
 (4<=ka)%nat -> old ka Q j<=M2K ka -> highBand ka (old ka Q j).
Proof.
 intros K B. destruct (older_floor ka Q j K) as [L V].
 destruct (due_band ka 0 K ltac:(lia)) as (R & [T _] & _).
 unfold highBand. split;[lia|]. split;[|exact V].
 unfold M2K in B. unfold D02K,upperP in *. lia.
Qed.
Lemma past_band ka Q m :
 (4<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m ->
 Forall (highBand ka) (writes ka Q m).
Proof.
 intros K M X. unfold writes. rewrite Forall_map,Forall_forall.
 intros j J. apply in_seq in J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (later_index ka Q j K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Lemma current_band ka Q m j :
 (4<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m -> (j<=m)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka (S Q)) j).
Proof.
 intros K M X J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Theorem cap_last ka Q m : (4<=ka)%nat -> (m<=Q)%nat ->
 (capS lam2 (kap2K ka) (M2K ka) (due ka Q) (writes ka Q m) <-> fitsLast ka Q m).
Proof.
 intros K M. unfold capS,writes,fitsLast. rewrite length_map,length_seq.
 pose proof (show_mass ka (S Q) m K ltac:(lia)) as T.
 replace (S Q-1)%nat with Q in T by lia. rewrite T.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold vL,lam2. lia.
Qed.
End Line.
End lin3h17_e546_band.

Module lin3e546_band.
Local Open Scope nat_scope.
Notation fitsLast := (@lin3h17_e546_band.fitsLast false).
End lin3e546_band.

Module lin3h17_e546_exact.
Import lin3e503_class lin3e503_high lin3h15_base lin3h15_e504_class lin3h15_e505_pay lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation marker_class := (@lin3h15_e504_class.marker_class LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Lemma paid_after ka Q j m : 4<=ka -> m<=Q -> j<=m ->
 fitsLast ka Q m -> first_date ka+j<=Q ->
 exact_high ka (exitPay ka Q j).
Proof.
 intros K M J X D. rewrite <-mark_out by assumption.
 apply class_full;[lia|exact (current_band ka Q m j K M X J)|].
 exact (proj2 (marker_class ka (S Q) j K ltac:(lia)) ltac:(lia)).
Qed.
End Line.
End lin3h17_e546_exact.

Module lin3h17_e546_all.
Import lin3e223_place lin3e38_fin lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation past_band := (@lin3h17_e546_band.past_band LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Lemma all_marks ka Q m :
 4<=ka -> m<=Q -> fitsLast ka Q m -> canLand ka Q m ->
 lin3e525_pass.tested lin3e15_inst.ucfz (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m).
Proof.
 intros K M X A. split.
 - eapply Forall_impl;[|exact (past_band ka Q m K M X)].
   intros r B. exact (conj (proj1 B) (band_max _ _ B)).
 - rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
   intros j J. apply in_seq in J.
   pose proof (current_band ka Q m j K M X ltac:(lia)) as B.
   split;[exact (conj (proj1 B) (band_max _ _ B))|].
   specialize (A j ltac:(lia)). rewrite <-(mark_out ka Q j K) in A. exact A.
Qed.
End Line.
End lin3h17_e546_all.

Module lin3x03_u_e525_root.
Import lin3e505_clock lin3h15_base lin3h15_e504_ok lin3h15_e505_turn lin3h15_e505_survive lin3h15_e506_prefix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation old_exact := (@lin3h15_e505_survive.old_exact LINE_).
Local Notation payments_iff := (@lin3h15_e506_prefix.payments_iff LINE_).
Lemma root_legacy ka Q v : 4<=ka -> ordinary Q v -> legacy ka Q v.
Proof.
 intros K O. apply (proj2 (old_exact _ _ _ K O)).
 intros d D H. assert (PC:paymentChecks ka).
 { exact (lin3x03_pay.every_payments ka K). }
 exact (proj1 (payments_iff ka) PC Q ltac:(unfold clean;lia) d D H).
Qed.
End Line.
End lin3x03_u_e525_root.

Module lin3x03_u_e546_all.
Import lin3e223_place lin3e503_direct lin3e38_fin lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e505_pay lin3h17_e546_band
 lin3h17_e546_exact lin3h17_e546_all.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation root_legacy := (@lin3x03_u_e525_root.root_legacy LINE_).
Local Notation paid_after := (@lin3h17_e546_exact.paid_after LINE_).
Theorem all_dates ka Q m G a b :
 4<=ka -> fitsLast ka Q m -> ordinary Q (m,G,a,b) ->
 lin3e525_pass.tested lin3e15_inst.ucfz (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _=>merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K H O. pose proof (old_enough _ _ O) as M. change (m<=Q) in M.
 destruct (root_legacy _ _ _ K O) as [A X].
 split.
 - apply all_marks;[exact K|exact M|exact H|].
   intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   + exact (proj1 (paid_after ka Q j m K M J H D)).
   + apply A;lia.
 - destruct a as [g|];[|exact I].
   destruct (le_dec (first_date ka+m) Q) as [D|D].
   + exact (proj2 (paid_after ka Q m m K M (le_n _) H D)).
   + apply X;lia.
Qed.
End Line.
End lin3x03_u_e546_all.

Module lin3e546_all.
Import lin3e255_tick lin3e504_class lin3e504_update lin3e525_tick lin3e504_hist lin3e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Notation all_dates := (@lin3x03_u_e546_all.all_dates false).
Lemma must_fit ka Q m i j k :
 4<=ka -> m<=Q ->
 budgeted (root ka i j k) (due ka Q) (writes ka Q m) ->
 fitsLast ka Q m.
Proof.
 intros K M (_ & _ & _ & H).
 rewrite rewrite_row in H by assumption. unfold lin3h15_e504_class.writes in H.
 rewrite Forall_map,Forall_forall in H.
 assert (J:In m (seq 0 (S m))) by (apply in_seq;lia).
 pose proof (proj2 (proj1 (H m J))) as A.
 rewrite written_value in A by lia. exact A.
Qed.
End lin3e546_all.

Module lin3h17_e546_gate.
Import lin3e34_tr lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation cap_last := (@lin3h17_e546_band.cap_last LINE_).
Definition rootLimit ka Q :=
 let m:=markerAt 2 Q in let V:=vL lam2 (kap2K ka) in
 (muL lam2^Z.of_nat m * (lam2^Z.of_nat Q * V (due ka 0))
     <= lam2^Z.of_nat m * V (M2K ka))%Z.
Theorem limit_iff ka Q : 4<=ka ->
 (rootLimit ka Q <-> fitsLast ka Q (markerAt 2 Q)).
Proof.
 intro K. assert (M:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 rewrite <-(cap_last _ _ _ K M).
 unfold capS,writes. rewrite length_map,length_seq.
 pose proof (due_mass ka Q 0 K) as E. rewrite Nat.add_0_r in E. rewrite E.
 reflexivity.
Qed.
End Line.
End lin3h17_e546_gate.

Module lin3e507_seq.
Local Open Scope nat_scope.
Notation fee := (@lin3h16_e507_seq.fee false).
End lin3e507_seq.

Module lin3e512_range.
Local Open Scope nat_scope.
Notation payout := (@lin3h16_e512_range.payout false).
Notation age_more := lin3h16_e512_range.age_more.
End lin3e512_range.

Module lin3h16_e513_gap.
Import lin3e223_place lin3e257_budget lin3e230_cost lin3e512_turn lin3e230_tight lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap.
Section Line.
Context {LINE_ : Line}.
Definition lock ka d j := far ka d (N.of_nat (j-2)).
Definition saved ka d j := thirdGap (upperP ka) (lock ka d j).
Lemma lock_value ka d j :
 lock ka d j=frozen (upperP ka) j (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [lock far lastRow advance startRow localNext snd frozen exitPay].
 reflexivity.
Qed.
End Line.
End lin3h16_e513_gap.

Module lin3h17_e513_gap.
Import lin3e223_place lin3e257_div lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque bill payout fee.
Section Line.
Context {LINE_ : Line}.
Definition cost ka d := bill (upperP ka) (payout ka d) (fee ka d)/15.
Definition rest ka d j := saved ka d j-cost ka d.
End Line.
End lin3h17_e513_gap.

Module lin3e513_gap.
Local Open Scope nat_scope.
Notation cost := (@lin3h17_e513_gap.cost false).
Notation rest := (@lin3h17_e513_gap.rest false).
Notation saved := (@lin3h16_e513_gap.saved false).
Notation lock_value := (@lin3h16_e513_gap.lock_value false).
End lin3e513_gap.

Module lin3h17_e514_place.
Import lin3e20_zone lin3e223_place lin3e299_loose lin3h15_base lin3h17_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Opaque upperP.
Definition placed ka d v := loose (Pnx (upperP ka)) (rest ka d v).
End Line.
End lin3h17_e514_place.

Module lin3e514_place.
Local Open Scope nat_scope.
Notation placed := (@lin3h17_e514_place.placed false).
End lin3e514_place.

Module lin3h17_e515_fund.
Import lin3e223_place lin3e257_budget lin3e512_turn lin3e288_reserve lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque upperP.
Section Line.
Context {LINE_ : Line}.
Lemma far_save ka d G :
 far ka d G=save (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [far lastRow advance startRow localNext snd save hold exitPay].
 reflexivity.
Qed.
End Line.
End lin3h17_e515_fund.

Module lin3e515_fund.
Local Open Scope nat_scope.
Notation far_save := (@lin3h17_e515_fund.far_save false).
End lin3e515_fund.

Module lin3h17_e516_origin.
Import lin3e504_age lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_survive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque aged due.
Section Line.
Context {LINE_ : Line}.
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Lemma rise_mark ka d j : (4<=ka)%nat ->
 exitPay ka (j+d) j=aged ka j (due ka d).
Proof.
 intro K. rewrite written_exit by lia. unfold atAge.
 replace (j+d-j)%nat with d by lia. replace (j+d-d)%nat with j by lia. reflexivity.
Qed.
End Line.
End lin3h17_e516_origin.

Module lin3e516_origin.
Import lin3e504_hist lin3e504_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque aged lin3h15_e504_hist.due.
Notation rise_mark := (@lin3h17_e516_origin.rise_mark false).
Definition anchor ka d := aged ka (d-1) (due ka d).
End lin3e516_origin.

Module lin3e516_price.
Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e227_upper lin3e230_cost lin3e42_fast lin3e508_dist lin3e297_threshold lin3e288_reserve.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A B U.
 pose proof (cost_merge _ _ R U) as L.
 pose proof (lin3e297_threshold.merge_floor P b R B) as V.
 pose proof (quad_pos (P+P)) as T. rewrite quad_plus in T,V.
 unfold rich in H. unfold save,hold,gz,MRof in *. cbv zeta.
 rewrite !Z2N.id by lia. lia.
Qed.
End lin3e516_price.

Module lin3e549_fee.
Import lin3e39_link lin3e41_tow lin3e237_value lin3e229_hit lin3e230_cost lin3e257_div lin3e271_full lin3e288_reserve lin3e42_fast lin3e34_tr
 lin3e516_price lin3e525_tick lin3e259_origin lin3e288_class.
Local Open Scope Z_scope.
Definition trainAt d x :=
 train_cost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Definition fromRow d x :=
 token (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x).
Definition toRow d x G :=
 further (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x)
   (save (dP d) G (reG (dlam d) (dkap d) x) (rbG (dlam d) (dkap d) x)).
Definition payable4 d x :=
 let l:=dlam d in let k:=dkap d in
 0<=reG l k x /\ 0<=rbG l k x<=dM d /\ 0<=rcG l k x /\ 0<=rdG l k x.
Local Opaque token thirdGap bill.
Lemma train_eq d x :
 LvD d -> payable4 d x ->
 Z.of_N (trainAt d x)=hitCost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Proof. intros D (_ & [B _] & C & _). exact (train_price d _ _ D B C). Qed.
Lemma fromRow_exact d x :
 LvD d -> payable4 d x -> 15*(fromRow d x-6)=income d x.
Proof.
 intros D H. unfold fromRow. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite train_eq by assumption.
 unfold income,EXG,Psi15G,g3G,hitCost. cbv zeta. ring.
Qed.
Local Transparent thirdGap bill.
Lemma toRow_exact d x G :
 LvD d -> RegA (dP d) -> payable4 d x -> rich (dP d) G ->
 15*toRow d x G=15*Z.of_N G+linkPhi d x.
Proof.
 intros D R H T. pose proof H as (A & [B U] & C & X).
 pose proof (max_width d D) as M.
 pose proof (proj2 (exact_fees (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x))) as F.
 unfold toRow,further,thirdGap.
 rewrite save_exact by (try assumption;lia).
 rewrite Z.mul_sub_distr_l,F. unfold bill,price3. rewrite train_eq by assumption.
 unfold linkPhi,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3. cbv zeta. ring.
Qed.
End lin3e549_fee.

Module lin3h17_e546_cut.
Import lin3e259_index lin3h15_base lin3h17_e546_order lin3h17_e546_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem prior_limit ka Q R :
 4<=ka -> Q<=R -> rootLimit ka R -> rootLimit ka Q.
Proof.
 intros K H. induction H as [|R L IH];[auto|].
 intro X. apply IH. apply (proj2 (limit_iff ka R K)).
 apply (proj1 (limit_iff ka (S R) K)) in X.
 assert (C:markerAt 2 R<=R) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (R+1) 2);lia).
 assert (B:markerAt 2 R<=markerAt 2 (S R)<=S R) by
   (unfold markerAt;pose proof (Nat.div_mod (R+1) 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound (R+1) 2 ltac:(lia));pose proof (Nat.div_mod (S R+1) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S R+1) 2 ltac:(lia));lia).
 eapply Z.le_trans;[exact (later_index ka (S R) (markerAt 2 R) K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S (S R)) (markerAt 2 R) (markerAt 2 (S R)) K ltac:(lia))|exact X].
Qed.
End Line.
End lin3h17_e546_cut.

Module lin3h17_e549_bounds.
Import lin3e530_ledger lin3e27_geo lin3e38_k2 lin3e259_index lin3e38_fin lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_update
 lin3h15_e505_pay lin3h17_e546_band lin3h17_e546_gate lin3h17_e546_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma starting_at ka Q : 4<=ka ->
 inputAt lam2 (kap2K ka) (due ka 0) Q=due ka Q.
Proof.
 intro K. induction Q as [|Q IH];[reflexivity|].
 change (lam2*inputAt lam2 (kap2K ka) (due ka 0) Q+kap2K ka=due ka (S Q))%Z.
 rewrite IH. symmetry. exact (due_step ka Q K).
Qed.
Lemma dated_bounds ka Q R m :
 4<=ka -> Q<=R -> rootLimit ka R -> m=markerAt 2 Q ->
 (0<=passAt lam2 (kap2K ka) (due ka 0) Q m<=M2K ka)%Z.
Proof.
 intros K H L ->. pose proof (proj1 (limit_iff _ _ K) (prior_limit ka Q R K H L)) as B.
 unfold passAt. rewrite starting_at by exact K.
 change (0<=exitPay ka Q (markerAt 2 Q)<=M2K ka)%Z.
 rewrite <-mark_out by exact K.
 assert (J:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 pose proof (current_band ka Q _ _ K J B (le_n _)) as Y.
 split;[|exact (band_max _ _ Y)].
 pose proof (proj1 Y) as T. unfold lo2K in T. unfold mark. lia.
Qed.
End Line.
End lin3h17_e549_bounds.

Module lin3h16_e513_seed.
Import lin3e223_place lin3h15_base lin3h16_e507_seq lin3h16_e512_turn lin3h16_e513_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition firstRow ka j := lastRow ka 0 (N.of_nat (j-2)).
Lemma first_shape ka j :
 firstRow ka j=(2,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka 0),Some (lock ka 0 j)).
Proof. exact (last_shape ka 0 (N.of_nat (j-2))). Qed.
End Line.
End lin3h16_e513_seed.

Module lin3e516_order.
Import lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition odd_at n x := exists z, x=p4 n*(1+2*z).
Lemma odd_times n m x y : odd_at n x -> odd_at m y -> odd_at (n+m) (x*y).
Proof.
 intros [a ->] [b ->]. exists (a+b+2*a*b). rewrite quad_plus. ring.
Qed.
Lemma odd_unit n x y : odd_at 0 x -> odd_at n y -> odd_at n (x*y).
Proof. exact (odd_times 0 n x y). Qed.
End lin3e516_order.

Module lin3h18_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3h16_e512_turn lin3h15_e505_pay lin3h16_e507_seq lin3e525_tick.
Local Open Scope nat_scope.
Definition callAmount ka d (G:N) : Z :=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) (@lin3h16_e507_seq.fee true ka d)
   (@lin3h16_e512_turn.far true ka d G).
End lin3h18_touch.

Module lin3h17_e557_band.
Import lin3e530_ledger lin3e259_index lin3e38_fin lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h17_e546_order
 lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Lemma actual_range ka q m R :
 (4<=ka)%nat -> (q<=R)%nat -> rootLimit ka R -> m=markerAt 2 q ->
 0<=exitPay ka q m<=M2K ka.
Proof.
 intros K Q L M. pose proof (dated_bounds _ _ _ _ K Q L M) as B.
 unfold passAt in B. rewrite starting_at in B by exact K. exact B.
Qed.
Definition gateRange ka (d:nat) :=
 let y:=exitPay ka in
 0<=y (2*d)%nat d /\
 0<=y (2*d+1)%nat (S d)<=y (2*d+3)%nat (S (S d)) /\
 y (2*d+1)%nat (S d)<=M2K ka /\
 0<=y (2*d+2)%nat (S d)<=M2K ka /\
 0<=y (2*d+3)%nat (S (S d))<=M2K ka.
Lemma at_four ka d :
 (4<=ka)%nat -> rootLimit ka (2*d+3) -> gateRange ka d.
Proof.
 intros K L.
 assert (B:forall q m,(q<=2*d+3)%nat -> m=markerAt 2 q ->
     0<=exitPay ka q m<=M2K ka).
 { intros q m Q M. exact (actual_range _ _ _ _ K Q L M). }
 assert (O:exitPay ka (2*d+1) (S d)<=exitPay ka (2*d+3) (S (S d))).
 { rewrite <-!mark_out by exact K. unfold mark. rewrite !written_value by lia.
   eapply Z.le_trans;[apply later_index;[exact K|lia]|].
   eapply Z.le_trans;[apply later_index;[exact K|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply older_index;lia. }
 unfold gateRange. cbv zeta. split.
 - exact (proj1 (B (2*d)%nat d ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia))).
 - destruct (B (2*d+1)%nat (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)).
   split;[split;assumption|]. split;[assumption|]. split;apply B;try lia;unfold markerAt;cbn [Nat.sub Nat.add];[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
End Line.
End lin3h17_e557_band.

Module lin3e557_band.
Local Open Scope nat_scope.
Notation actual_range := (@lin3h17_e557_band.actual_range false).
Notation gateRange := (@lin3h17_e557_band.gateRange false).
Notation at_four := (@lin3h17_e557_band.at_four false).
End lin3e557_band.

Module lin3h17_e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e255_tick lin3e257_measured lin3e223_place lin3h15_base lin3h15_e505_pay
 lin3h16_e507_bill lin3h16_e507_seq lin3h17_e557_band lin3h17_e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Lemma long_hit ka d x :
 (4<=ka)%nat -> gateRange ka d ->
 hitValue (upperP ka) x (Z.of_N (fee ka d))=realHit ka d x.
Proof.
 intros K (_ & (B & _) & _ & (C & _) & _).
 change (hitValue (dP (lowD ka 3)) x
    (Z.of_N (train_cost (dP (lowD ka 3)) (exitPay ka (2*d+1) (S d)) (exitPay ka (2*d+2) (S d))))=realHit ka d x).
 rewrite (train_price (lowD ka 3) _ _ (root_ok ka (ka+5) (ka+6) 3 ltac:(lia)) B C).
 change (dP (lowD ka 3)) with (upperP ka).
 rewrite hit_closed by (exact (proj1 (regA_PL ka 1 ltac:(lia)))).
 replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
 rewrite !rise_mark by exact K. reflexivity.
Qed.
End Line.
End lin3h17_e557_hit.

Module lin3e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation long_hit := (@lin3h17_e557_hit.long_hit false).
Lemma cost_floor f b c : LvD f -> 0<=b -> 0<=c ->
 (4100<=train_cost (dP f) b c)%N.
Proof.
 intros D B C. apply N2Z.inj_le. rewrite train_price by assumption.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
 set (P:=dP f) in *. fold (tollL P) in A.
 unfold hitCost. lia.
Qed.
End lin3e557_hit.

Module lin3e512_guard.
Local Open Scope nat_scope.
Notation witness := (@lin3h16_e512_guard.witness false).
End lin3e512_guard.

Module lin3e512_hit.
Local Open Scope nat_scope.
Notation carryA := (@lin3h16_e512_hit.carryA false).
Notation carryB := (@lin3h16_e512_hit.carryB false).
Notation height := (@lin3h16_e512_hit.height false).
Notation comp_next := (@lin3h16_e512_hit.comp_next false).
Notation carry_residue := (@lin3h16_e512_hit.carry_residue false).
Notation combine_hit := lin3h16_e512_hit.combine_hit.
End lin3e512_hit.

Module lin3h17_e527_four.
Import lin3e512_turn lin3h15_base lin3h15_e525_plan lin3h16_e512_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Lemma three_calls ka d G z :
 calls ka (2*d) 3 (startRow d G) z (lastRow ka d G) z.
Proof.
 unfold lastRow. replace (2*d+1) with (S (2*d)) by lia.
 replace (2*d+2) with (S (S (2*d))) by lia.
 exists z. split;[reflexivity|]. exists z. split;[reflexivity|].
 exists z. split;[reflexivity|]. split;reflexivity.
Qed.
End Line.
End lin3h17_e527_four.

Module lin3h17_top.
Import lin3e20_zone lin3e512_turn lin3h15_base lin3h15_e525_root lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Lemma top_four ka d G z :
 call ka (2*d+3) (lastRow ka d G) [] z ->
 calls ka (2*d) 4 (startRow d G) [] (startRow (S (S d)) (refund ka d)) z.
Proof.
 intro C. destruct (three_calls ka d G []) as (a & V & b & X & y & Y & E & ->).
 exists a. split;[exact V|]. exists b. split;[exact X|]. exists (@nil lev). split;[exact Y|].
 cbn [calls]. rewrite E. replace (S (S (S (2*d)))) with (2*d+3) by lia.
 exists z. split;[exact C|]. rewrite restart_fields. auto.
Qed.
End Line.
End lin3h17_top.

Module lin3h32_touch.
Import Znumtheory Zpow_facts lin3e223_place lin3h15_e504_hist lin3e525_tick lin3h15_e505_pay lin3h16_e512_turn lin3h18_touch.
Local Open Scope nat_scope.
Lemma root_amount ka D G : 5<=ka ->
 further (upperP ka) (lastPaid (upperP ka) (@lin3h15_e504_hist.due true ka (2*D+3)) (@lin3h15_e504_class.writes true ka (2*D+3) (S (S D))))
   (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G)=callAmount ka D G.
Proof.
 intro K. unfold lin3e525_tick.lastPaid,callAmount.
 rewrite (@lin3h15_e505_pay.last_out true ka (2*D+3) (S (S D)) (PeanoNat.Nat.lt_le_incl 4 _ K) ltac:(lia)). reflexivity.
Qed.
End lin3h32_touch.

Module lin3e513_arrive.
Import lin3e504_hist lin3e502_date lin3e374_dates lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Lemma third_date ka : due ka 3=balanceAt ka 44 9.
Proof. unfold lin3h15_e504_hist.due,lin3h15_base.irr,remB. rewrite (proj1 (dated_indices 3)),(proj2 (dated_indices 3)). reflexivity. Qed.
End lin3e513_arrive.

Module lin3e498_short.
Import lin3s7_blk lin3r20_jumpc lin3e19_can lin3e12_inv2 lin3e495_res lin3e9_inv lin3e12_unit2.
Local Open Scope N_scope.
Definition land_number (P:N) (h:nat) (c : Z) : bool :=
  let Ym := Z.to_N (((-12-3*Z.of_N P) + 4 - (c - c mod 4)) mod mZ h) in
  let om := lin3c7_cross.lowWL Ym h in
  Nat.leb 3 h && (N.of_nat h<=?P) && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0)%N &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => ((P - N.of_nat h) <=? s1)%N && ((P - N.of_nat h) <=? s2)%N
    | _, _ => false
    end
  | None => false
  end.
Definition merge_number (p:N) (k0 jw : nat) (dm : N) : bool :=
  let M := p4 (S (S jw)) in
  let xm := (M - dm) mod M in
  Nat.leb 2 k0 && Nat.leb k0 jw && (N.of_nat (2*k0+jw+2)<=?p) && (4 * (2*p+1) + 7 <=? p4 k0)
  && (dm mod 4 =? 0) && negb (dm =? 0)
  && (okb (lin3c7_cross.lowWL xm (S jw)) && (Tv (lin3c7_cross.lowWL xm (S jw)) + 4*(p+1)+7<=?4^N.of_nat (S (S jw))))
  && negb ((xm / p4 jw) mod 4 =? 3) && okb (lin3c7_cross.lowWL (4 * xm) (jw + 1)).
Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition high_size ka := 184*((lin3e93_sweep.p4 ka-1)/3)+48.
Definition high_test ka i t h :=
 let P:=high_size ka in let c:=upper_res ka i t (S h) in
 (land_number (Z.to_N P) h c,
 merge_number (Z.to_N P) (ka+5) h (Z.to_N ((12*P+16+4*c) mod (lin3e93_sweep.p4 (S (S h)))))).
End lin3e498_short.
