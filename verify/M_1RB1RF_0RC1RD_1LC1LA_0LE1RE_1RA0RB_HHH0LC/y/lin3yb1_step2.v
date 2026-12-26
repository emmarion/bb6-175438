(* lin3yb1_step2 (stage lin3yb1): the step over the general orbit with the low root of remainder 3.  Written by work/lin3yb1/gen_mid2.py. *)
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3xs6_z_ex6_tie lin3x21_open.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e395_band lin3e41_tow lin3e51_wakef lin3e525_tick lin3e572_start lin3e584_row lin3e626_kind lin3e739_pay lin3e769_width lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f85_top lin3xs6_z_f85_top lin3h100_zone lin3xs6_z_h100_zone lin3i22_rear lin3i25_band lin3i25_sizes lin3i38_root lin3i42_end lin3r_rules lin3v05_band lin3v05_end lin3v17_line lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3x03_mid lin3x03_root lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3x21_open lin3ex6u_c_x06_base lin3ex6u_c_x06_line lin3ex6u_c_x06_step lin3x34_cap lin3xb7_lend lin3xs6_z_xb7_lend lin3xf3_omid lin3xf3_lstep lin3xs6_z_xf3_lstep lin3ya0_z_xf3_lstep lin3xf3_root.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e570_row lin3e584_row lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_gate lin3h22_values lin3h92_meter lin3h94_tail lin3e41_fin lin3i38_root lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i48_shape lin3i49_form lin3ex6_open lin3ex6_mid lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3x21_open lin3x03_mid lin3xs6_z_x07_site lin3xs6_z_x07_lend lin3x08_ready lin3xb7_link lin3xs6_z_xb7_link lin3xs6_z_xb7_lend lin3xf3_root lin3xf3_mid lin3xf3_guard lin3xs6_z_xf3_guard lin3xs6_z_xf3_lstep lin3ya0_z_xf3_lstep lin3ya0_z_xf3_olstep lin3xs6_z_x14_line lin3x32_frame lin3i22_rear lin3ya0_width lin3e565_seed lin3e83_law lin3i43_rows lin3x12_line lin3h68_price lin3xf3_olevel lin3xf3_ofree lin3xs6_z_xf3_ofree lin3xf3_level lin3ya0_z_xf3_level lin3xf3_olevel lin3ya0_z_xf3_olevel lin3xf3_orbit lin3xf3_free lin3xs6_z_xf3_free lin3ya0_z_xf3_num lin3xf3_num lin3xs6_z_x14_guard lin3ex6u_y01h_rows lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3w48_c_y01g_num lin3ya0_z_w48_c_x12_line lin3ya0_z_w48_c_y01g_fast lin3ya0_z_w48_c_x40_num lin3xg2_dates lin3ya0_z_ex6u_base.
From L3 Require lin3xg2_call lin3yb1_mid2.
From L3 Require Import lin3ya7_third.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_rest.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation bump := lin3i38_root.bump.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Section Step.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation profile := lin3e584_row.profile.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation open_next := lin3ex6u_c_x06_step.open_next.
Theorem line_step_orbitOG n m CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3xg2_call.midOrbitG n m j lc lt qs hc P g ws -> lin3xf3_root.rootPartR n m CR v0 (bump ws) (bump (bump ws)) ->
 lin3xs6_z_x07_site.lineStopV n CR v0 (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe ->
 lin3xs6_z_xf3_lstep.lineRowsK n CR v0 mm z fr qe (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Orb RP Pass LR Start Run End.
 exact (lin3ya0_z_xf3_lstep.line_stepK n CR v0 z j Pr res mm fr qe _ src dst0 K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn
   (lin3yb1_mid2.line_midGO n m CR v0 j lc lt qs hc P g ws ltac:(clear - K9;unfold ka in K9;lia) J Cert Lf Orb RP) Pass LR Start Run End).
Qed.
Theorem pair_step_anyOG n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m CR v0 j mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws -> lin3xf3_root.rootPartR (S n) m CR v0 (bump ws) (bump (bump ws)) ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lin3xs6_z_xf3_lstep.lineRowsK (S n) CR v0 mm (S z) fr qe (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (line_step_orbitOG (S n) m CR v0 (S z) j Pr res mm fr qe lc lt qs hc P g ws src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) J Cert Lf Band HF HW Mid RP LPass LR Start Run Out).
Qed.
Theorem pair_step_lowROG lowa lowb n0 z hh rc cb m CR v0 j mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws -> lin3xf3_root.rootPartR (S n) m CR v0 (bump ws) (bump (bump ws)) ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lin3xs6_z_xf3_lstep.lineRowsK (S n) CR v0 mm (S z) fr qe (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 J Cert Lf Mid RP LPass LR Start Run Out.
 exact (pair_step_anyOG n0 z _ _ m CR v0 j mm fr qe lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out).
Qed.
End Step.
Theorem third_restG z m L fr qe all lc lt qs hc P g ws (src dst0:Q*tape) : let N:=S (S (S (S z))) in let C:=lin3x03_mid.cutDate m 3 in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> level N<=16*m+43 -> 2*(8*level N+64)<=C -> S C<=L -> (valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upn N))%Z ->
 lowThird N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> lineExit N (S L) fr qe -> fr<>FV ->
 lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws ->
 lin3xf3_root.visitedOnce (Pnx (upn N)) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m)) (bump ws) ->
 (forall wz,lin3v20_mid.midRows lt qs (bump ws) wz -> wz=all) -> length all=N -> winOK N (S z) (S C) (S L) qe (rowsGrow all+rowGrow (d0 N) (r0 N) (S C) (S L)) ->
 (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) -> lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (FE,3) (F1,3) lo hi all) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N C Z1 K9 K41 Lf HD Big Late Zero (Th & Wide) Room Ex Nf Orb Ag Sh Len Win Lk Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (K7:7<=level N) by (clear - K9;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 pose proof Th as (Lim & Over & Price & _ & LateC). change (S C<QLn N) in LateC. pose proof Price as (Odd & _ & Cap).
 pose proof (lin3x08_ready.ready_after N C K7 (conj Lim Over) Odd LateC) as Rd.
 pose proof (lin3xf3_root.third_refusal N m (bump ws) K7 HD Th Room Ag) as Rp.
 assert (Big1:2*(8*level N+64)<=S C) by (clear - Big;lia).
 pose proof (exit_stopV N (S C) (lin3xf3_root.thirdRow N m) (S L) fr qe Rd Big1 Ex) as St.
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3i42_link.botOKG (dP (d0 N)) (FE,3) (lin3xf3_root.thirdRow N m) /\ lin3xs6_z_x07_lend.frontV (lin3xf3_root.thirdRow N m)=(FE,3)).
 { apply (lin3xf3_guard.third_slot N m K7);rewrite EC;[exact Lim|exact Wide]. }
 destruct Win as (Fl & Lw & Hh & Hc). cbv zeta in Fl,Lw,Hh.
 set (T:=topT N (S z)) in *. set (gr:=rowGrow (d0 N) (r0 N) (S C) (S L)) in *.
 assert (LR:lin3xs6_z_xf3_lstep.lineRowsK N (S C) (lin3xf3_root.thirdRow N m) (S L) (S z) fr qe (lin3v20_mid.midRows lt qs (bump ws))).
 { unfold lin3xs6_z_xf3_lstep.lineRowsK. cbv zeta. intros wz Mw. rewrite (Sh wz Mw). clear wz Mw.
   assert (Len2:length all=3+S z) by (rewrite Len;reflexivity).
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia).
   assert (Lo:Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=qe-(2*(3+S z)+1)).
   { rewrite Len. pose proof (lin3i48_shape.scale_top (level N) (S z)) as Sc. change (3+S z) with N in Sc. rewrite Sc,EZ. rewrite EZ2 in Fl. revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with T. generalize T qe. clear. intros. lia. }
   assert (Hi:qe+gr+rowsGrow all+4<=limit (Pnx (upn N))).
   { pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. generalize qe (limit (upn N)) (limit (Pnx (upn N))) (rowsGrow all) gr. clear. intros. lia. }
   assert (Fl2:2*(3+S z)+1<=qe) by (revert Fl;generalize T;clear;intros;lia).
   pose proof (lin3w03_size.root_floor (level N) (S z)) as Rf0. change (dP (lin3e584_row.profile (level N) (S (S z)))) with T in Rf0.
   destruct (lin3xs6_z_xf3_guard.third_guard N C L _ K7 Rd Odd Cap Late Zero Big (proj1 Sl) fr (qe-(2*(3+S z)+1)+2*(3+S z)+1) qe Nf) as (Rg & Pos).
   { change (dP (d0 N)) with (upn N). revert Fl Rf0. generalize T qe (Pnx (upn N)). clear. intros. lia. }
   { change (dP (d0 N)) with (upn N). fold gr. revert Hc. generalize qe gr (rowsGrow all) (limit (upn N)). clear. intros. lia. }
   exists (qe-(2*(3+S z)+1)),qe,3,(F1,3). split;[|split;[exact Len2|split;[reflexivity|]]].
   - unfold lin3xs6_z_xb7_lend.guardsLK. rewrite Len2. split;[clear - Late;lia|]. split;[exact Nf|]. split;[clear - Fl2;lia|]. split;[exact Rg|]. split;[rewrite (proj2 Sl);exact (Lk _ _ Lo Hi)|exact Pos].
   - unfold lin3xs6_z_x07_lend.winV. rewrite Len2. intros q' (_ & W2 & W3).
     cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP (d0 N)) with (upn N) in W3. fold T.
     revert Lw Hh W2 W3. fold gr. generalize T qe ((S L-S C)*(upn N+3)) (lin3i42_low.rowsLowG all) (rowsGrow all) gr. clear. intros. lia. }
 exact (pair_step_lowROG lowa lowb (S (S z)) z hh rc cb m (S C) _ 80 (S L) fr qe lc lt qs hc P g ws src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Rp St LR Start Run Out).
Qed.
