(* lin3ya4_rear4, by hand (stage lin3ya4): EVERY STOP OF THE CHILD OVER ANY SWEEPABLE ROOT ROW (lin3ya4_rear0.RearStop), and THE STOP COVER.
   rear_mode / rear_exitS : a stop from an exit of the trail and a law of the site over any rear.   rear_two, rear_four : CrossTwo and CrossFour with R <= 15/4.   rear_full : MergeFour from R > 75/11 on, marker 0 there or gone one turn later.   rear_quad : MergeFour with the shorter child (lin3ya5).
   rear_cover : at every child level a RearStop, or one of three gaps, each a statement about R alone.  The gap KID_toll of the root-by-root cover (lin3xv1_kidm) is not here: it belongs to First roots, whose row has no RootSweep.
   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num.
From L3 Require lin3xs6_z_x48_gstop lin3x48_gstop lin3e787_stop lin3e699_pin lin3e83_law lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e705_end lin3e705_gate lin3e700_space lin3e710_exact lin3e91_chain lin3e20_zone lin3e712_rest lin3f01_site lin3f02_site lin3f02_last lin3f03_guard lin3f01_guard lin3v04_band lin3v04_tail lin3w23_marker lin3w41_band lin3w41_series lin3w48_c_w41_level lin3x04_stop lin3x04_step lin3x05_shape lin3ex4_kid lin3xe9_pass lin3xs4_stop lin3xs4_more lin3xs4_kid lin3xs6_z_x04_exits lin3xs6_z_w32_cthree lin3xs8_band lin3xs8_series lin3xs8_stop lin3ya8_z_xs8_kstop lin3xm8_stop lin3xp0_stop lin3xu6_stop lin3xu6_exit lin3xu6_reg lin3xu6_kid lin3xu6_branch lin3xu9_reg lin3xu9_kid lin3ya8_z_xu5_kid lin3ya8_z_xu6_kid lin3ya8_z_xu9_kid lin3ya8_z_xt6_kid lin3xv1_date lin3xv1_margin lin3xv1_kidm lin3xv1_kid lin3xv1_cover lin3ya5_kid lin3ya5_kstop lin3ya5_side lin3ya5_cover lin3ya4_rear0 lin3ya4_rear1 lin3ya4_rear2 lin3ya4_rear3.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation pK := lin3e83_law.pK.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Notation lastMark k u := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation chooseStop := lin3e787_stop.chooseStop.
Local Opaque lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e699_pin.measured lin3e83_law.pK lin3e35_kap.PK lin3e223_place.upperP.
Section Stop.
Variables n z:nat.
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypotheses (Ek:k=z+7) (K4:k mod 4=0) (Pk:(64<=pK k)%Z).
Lemma K7r : 7<=k. Proof. clear -Ek. lia. Qed.
Lemma cb_ok a b : a<=4 -> b<=9 -> a*PK k+b<=4*PK k+9.
Proof. intros A B. pose proof (Nat.mul_le_mono_r a 4 (PK k) A). lia. Qed.
Theorem rear_exitS TD hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3ya5_kstop.trailExitS n TD hh cb -> lin3ya4_rear0.RearLaw n TD -> RearStop n hh cb.
Proof.
 intros Sz Cb U Ex Law. split;[exact Sz|]. exists TD. split;[exact Law|]. intros u m Sw.
 exact (lin3ya4_rear1.read_exit n TD hh cb u m K7r Cb (lin3w23_marker.last_marker k K7r Pk) Ex U Sw).
Qed.
(* the law of a chooser mode, over any rear *)
Lemma law_of mode : (forall rear c0,lin3xs4_stop.siteR n rear c0 -> exists dst,c0 -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst) -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros Law rear c Site. exact (lin3xu6_kid.kid_site n mode rear c K7r K4 (Law rear) Site). Qed.
Lemma law_guard mode : chooseStop k q=mode -> lin3f01_site.tailGuard n q mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof.
 intros Cs G. apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site.
 exact (lin3f01_site.selected_tail n q rear mode c (lin3e700_space.room_to_cross n K7r) (lin3f01_site.last_room n K7r) Test G Site).
Qed.
Lemma law_tail mode : lin3y03_num.tailStop k mode -> lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode).
Proof. intros (Cs & Ta). exact (law_guard mode Cs (lin3ex4_kid.guard_of n _ K7r Cs Ta (lin3f03_guard.arith_four k q _ Ta))). Qed.
Lemma exit_mode mode hh cb : lin3xs6_z_x04_exits.trailExit n mode hh cb -> lin3ya5_kstop.trailExitS n (fun rear=>lin3f01_site.tailData n q rear mode) hh cb.
Proof. intros H rear h a t g R Fb Td Pay. destruct (H rear h a t g R Fb Td Pay) as (E & X). subst h. exact X. Qed.
Theorem rear_mode mode hh cb : lin3xs4_kid.sizes n hh cb -> cb<=4*PK k+9 -> 4<=lin3e705_end.turnsLeft (S n) hh -> lin3xs6_z_x04_exits.trailExit n mode hh cb ->
 lin3ya4_rear0.RearLaw n (fun rear=>lin3f01_site.tailData n q rear mode) -> RearStop n hh cb.
Proof. intros Sz Cb U Ex Law. exact (rear_exitS _ hh cb Sz Cb U (exit_mode mode hh cb Ex) Law). Qed.
Lemma turns hh : 18+4*q<=hh<=20+4*q -> 4<=lin3e705_end.turnsLeft (S n) hh.
Proof. intro H. apply (lin3x04_stop.turns_any n z hh Ek). clear -H. lia. Qed.
Theorem rear_one : chooseStop k q=lin3e787_stop.CrossOne -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro Cs. destruct (lin3ya8_z_xu5_kid.one_parts n z Ek K4 Cs) as (_ & Cb & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n One K7r) Cb U Ex (law_of _ (fun rear c=>lin3xs4_more.one_siteO n rear c K7r Cs))).
Qed.
Theorem rear_two : lin3xm8_stop.twoLeanP k -> RearStop n (19+4*q) (2*PK k+4).
Proof.
 intros (Cs & Hi). destruct (Z_lt_le_dec (15*1021*lin3e699_pin.measured k q) (4*2^pK k)) as [Lo|Lo].
 - pose proof (conj Cs (conj Lo Hi)) as T.
   exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Two K7r) (lin3ya8_z_xu6_kid.two_cb n) (turns (19+4*q) ltac:(clear;lia)) (lin3ya8_z_xu6_kid.two_exit_kid n K7r K4 T) (law_of _ (fun rear c=>lin3xu6_reg.two_site_any n rear c K7r T))).
 - assert (T:lin3y03_num.tailStop k lin3e787_stop.CrossTwo) by exact (conj Cs (or_intror Lo)).
   split;[exact (lin3xs4_kid.sizes_of n Two K7r)|]. eexists. split;[exact (law_tail _ T)|].
   intros u m Sw. exact (lin3ya4_rear2.read_two n u m K7r K4 Cs (proj2 T) (turns (19+4*q) ltac:(clear;lia)) Sw).
Qed.
Theorem rear_four : lin3xu6_stop.fourLeanP k -> RearStop n (21+4*q) (4*PK k+9).
Proof.
 intros (Cs & Hi). destruct (Z_lt_le_dec (15*256*1021*1021*lin3e699_pin.measured k q) (4*2^pK k)) as [Lo|Lo].
 - pose proof (conj Cs (conj Lo Hi)) as T.
   exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Four K7r) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Ek) (lin3ya8_z_xu6_kid.four_exit_kid n K7r K4 T) (law_of _ (fun rear c=>lin3xu6_reg.four_site_any n rear c K7r T))).
 - assert (T:lin3y03_num.tailStop k lin3e787_stop.CrossFour) by exact (conj Cs (or_intror (lin3xu6_branch.four_low _ _ Lo))).
   split;[exact (lin3xs4_kid.sizes_of n Four K7r)|]. eexists. split;[exact (law_tail _ T)|].
   intros u m Sw. exact (lin3ya4_rear3.read_four n u m K7r K4 Cs (proj2 T) Sw).
Qed.
Theorem rear_merge : stopP k Full -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intros (B & _). pose proof (turns (20+4*q) ltac:(clear;lia)) as U. pose proof (lin3v04_band.full_stop _ _ B) as Cs.
 apply (rear_mode lin3e787_stop.MergeTwo _ _ (lin3xs4_kid.sizes_of n Full K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3xs6_z_x04_exits.merge_exit n K7r K4 B U)).
 apply law_of. intros rear c (Test & Site). rewrite Cs in Test,Site. cbn [lin3e787_site.selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q rear c (lin3e700_space.room_to_cross n K7r) Test (lin3v04_band.full_deficit k K7r B) Site).
Qed.
Theorem rear_drop : lin3xu9_reg.dropTwo k q -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro B. destruct (lin3ya8_z_xu9_kid.drop_parts n z Ek K4 B) as (U & Ex).
 apply (rear_exitS (lin3xu9_kid.dropTail n) _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3ya5_kstop.exit_plain n _ _ _ Ex)).
 intros rear c Site. exact (lin3xu9_kid.site_law_drops n rear c K7r K4 B Site).
Qed.
Theorem rear_three : stopP k Three -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro T. pose proof (turns (20+4*q) ltac:(clear;lia)) as U.
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U (lin3xs6_z_w32_cthree.three_exit n K7r K4 (proj1 T) (proj2 T) U) (law_tail _ T)).
Qed.
Theorem rear_strip : lin3xp0_stop.threeWideP k -> RearStop n (20+4*q) (3*PK k+8).
Proof.
 intro W. destruct (lin3ya8_z_xt6_kid.strip_parts n z Ek K4 W) as (Rm & U & Ex).
 exact (rear_mode _ _ _ (lin3xs4_kid.sizes_of n Three K7r) (cb_ok 3 8 ltac:(clear;lia) ltac:(clear;lia)) U Ex (law_of _ (fun rear c=>lin3xs4_more.three_siteO n rear c K7r (proj1 W) Rm))).
Qed.
Theorem rear_full : lin3xs8_band.fullFour k q -> (0<lastMark k (S q) -> lin3w41_band.liftFour k q) -> RearStop n (18+4*q) (PK k+4).
Proof.
 intros W Lf. pose proof K7r as K. pose proof (lin3xv1_date.root_before_stop k K) as Cq. pose proof (lin3x05_shape.root_big n z Ek) as Big.
 destruct (lin3w48_c_w41_level.lift_sides n z Ek) as (Rm & U4). split;[exact (lin3xs4_kid.sizes_of n Lift K)|]. exists (lin3ya4_rear0.putTail n). split.
 - intros rear c Site. destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
   destruct (lin3xs8_stop.full_siteR n rear c K W Rm Site In Te M Fit Fo Di) as (mid & Run & Pay & At).
   destruct (lin3f02_site.four_single n K4) as (E & One).
   destruct (lin3xs8_series.full_series n q (lin3e710_exact.externalGap k q) (lin3e700_space.room_to_cross n K) Rm (lin3xs8_band.chooses_full k q K W) Pay) as (_ & _ & _ & _ & _ & X & N).
   destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & Pg & F).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Pg)|]. do 5 eexists. split;[|exact (conj Pay F)].
   unfold lin3ya4_rear0.putTail. cbv zeta. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact (lin3xs8_band.fullcap k q ltac:(clear -K;lia) (lin3xs8_band.chooses_full k q K W))|reflexivity].
 - intros u m Sw. destruct (Nat.eq_dec (lastMark k (S q)) 0) as [G|G].
   + destruct Sw as (Root & Lt & Mb & Sw & _). intros B h a t g R Fb TD Pay. unfold lin3ya4_rear0.putTail in TD. cbv zeta in TD. destruct TD as (-> & -> & -> & Cap & ->).
     destruct (lin3xv1_cover.mark_split k ltac:(clear -Cq;lia)) as [J|J];[change (0<lastMark k (S q)) in J;rewrite G in J;destruct (Nat.lt_irrefl 0 J)|].
     exact (lin3ya8_z_xs8_kstop.child_rear n z Ek K4 Pk W J Rm U4 Cq Big u m B Fb g Pay Cap Root Lt Mb Sw).
   + assert (J:0<lastMark k (S q)) by (clear -G;lia). exact (lin3ya4_rear0.read_lift n z u m Ek K4 (Lf J) Rm U4 J Sw).
Qed.
(* marker 0 one turn later forces R > 9 (lin3xv1_kidm.mark_empty), so the band alone is enough *)
Theorem rear_full_any : lin3xs8_band.fullFour k q -> RearStop n (18+4*q) (PK k+4).
Proof.
 intro W. apply (rear_full W). intro J. destruct (Z_lt_le_dec (9*(1021*256*1021*lin3e699_pin.measured k q)) (2^pK k)) as [L|L];[exact (conj L (proj2 W))|].
 destruct (lin3xv1_kidm.mark_empty k K7r Pk (conj (conj (proj1 W) L) J)).
Qed.
Theorem rear_quad : lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k q -> RearStop n (21+4*q) (4*PK k+9).
Proof.
 intro B. rewrite <-(lin3ya5_side.side_kid n K7r K4) in B.
 apply (rear_exitS (lin3ya5_kid.quadKid n) _ _ (lin3xs4_kid.sizes_of n Four K7r) (le_n _) (lin3ya8_z_xu6_kid.four_turns n z Ek) (lin3ya5_kid.quad_exit_kid n z Ek K4 B)).
 intros rear c Site. exact (lin3ya5_kid.quad_site n z rear c Ek K4 B Site).
Qed.
Definition REARGAP (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ (lin3xv1_kid.KID_merge_four k /\ lin3ya5_cover.quadLeft k).
Theorem rear_cover : (exists hh cb,RearStop n hh cb) \/ REARGAP k.
Proof.
 pose proof K7r as K.
 assert (H:(exists hh cb,RearStop n hh cb) \/ lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ lin3xv1_kid.KID_merge_four k \/ lin3xv1_kid.KID_mark k).
 { apply (lin3xv1_kid.stop_split k _ K).
   - intro S. do 2 eexists. exact (rear_one S).
   - intro S. do 2 eexists. exact (rear_two S).
   - intro S. do 2 eexists. exact (rear_merge S).
   - intro S. do 2 eexists. exact (rear_drop S).
   - intro S. do 2 eexists. exact (rear_three S).
   - intro S. do 2 eexists. exact (rear_strip S).
   - intro S. do 2 eexists. exact (rear_four S).
   - intro W. left. do 2 eexists. exact (rear_full_any W). }
 unfold REARGAP. destruct H as [H|[H|[H|[H|H]]]];[tauto|tauto|tauto| |destruct (lin3xv1_kidm.mark_empty k K Pk H)].
 destruct (lin3ya5_cover.quad_or_left k H) as [B|B];[left;do 2 eexists;exact (rear_quad B)|tauto].
Qed.
End Stop.
