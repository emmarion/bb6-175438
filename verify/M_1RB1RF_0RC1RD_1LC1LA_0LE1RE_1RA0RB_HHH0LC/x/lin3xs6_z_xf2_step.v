(* lin3xs6_z_xf2_step: lin3xf2_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xf2_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e226_space lin3e395_band lin3e584_row lin3e93_sweep lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_root lin3ex6u_c_x06_base lin3ex6u_c_x06_step lin3ex6u_c_x07_step lin3xs6_z_ex6u_c_x07_step lin3f85_top lin3xs6_z_f85_top lin3i22_rear lin3i25_band lin3i25_sizes lin3r_rules lin3v05_end lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w09_root lin3x07_site lin3xs6_z_x07_site lin3x07_step lin3xs6_z_x07_step lin3x21_open.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require lin3xf2_root lin3xf2_mid.
From L3 Require Import lin3xf2_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation farX := lin3i25_sizes.farX.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation open_next := lin3ex6u_c_x06_step.open_next.
Local Notation lineRowsV := lin3xs6_z_x07_step.lineRowsV.
Theorem line_step_orbitR n m CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3xf2_root.midOrbitM n m j lc lt qs hc P g ws -> lin3w09_root.rootPart n m CR v0 ->
 lin3xs6_z_x07_site.lineStopV n CR v0 (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe ->
 lineRowsV n CR v0 mm z fr qe (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3xs6_z_f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Orb RP Pass LR Start Run End.
 exact (lin3xs6_z_ex6u_c_x07_step.line_stepV26 n CR v0 z j Pr res mm fr qe _ src dst0 K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn
   (lin3xf2_mid.line_midM n m CR v0 j lc lt qs hc P g ws ltac:(clear - K9;unfold ka in K9;lia) J Cert Lf Orb RP) Pass LR Start Run End).
Qed.
Theorem pair_step_anyR n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m CR v0 j mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xf2_root.midOrbitM (S n) m j lc lt qs hc P g ws -> lin3w09_root.rootPart (S n) m CR v0 ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lineRowsV (S n) CR v0 mm (S z) fr qe (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3xs6_z_f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (line_step_orbitR (S n) m CR v0 (S z) j Pr res mm fr qe lc lt qs hc P g ws src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) J Cert Lf Band HF HW Mid RP LPass LR Start Run Out).
Qed.
Theorem pair_step_lowRR lowa lowb n0 z hh rc cb m CR v0 j mm fr qe lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xf2_root.midOrbitM (S n) m j lc lt qs hc P g ws -> lin3w09_root.rootPart (S n) m CR v0 ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lineRowsV (S n) CR v0 mm (S z) fr qe (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 J Cert Lf Mid RP LPass LR Start Run Out.
 exact (pair_step_anyR n0 z _ _ m CR v0 j mm fr qe lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out).
Qed.
