(* lin3xs6_z_xk6_step: lin3xk6_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xk6_step. *)
From L3 Require lin3w09_root lin3xk6_link lin3xs6_z_xk6_link lin3ex6_open lin3ex6_mid lin3ex6_tie lin3xs6_z_ex6_tie lin3x21_open.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e395_band lin3e41_tow lin3e51_wakef lin3e525_tick lin3e572_start lin3e584_row lin3e626_kind lin3e739_pay lin3e769_width lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f85_top lin3xs6_z_f85_top lin3h100_zone lin3xs6_z_h100_zone lin3i22_rear lin3i25_band lin3i25_sizes lin3i38_root lin3i42_end lin3r_rules lin3v05_band lin3v05_end lin3v17_line lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3x03_mid lin3x03_root lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3x21_open lin3ex6u_c_x06_base lin3ex6u_c_x06_line lin3xs6_z_ex6u_c_x06_line lin3ex6u_c_x06_step lin3x34_cap lin3xk6_lend lin3xs6_z_xk6_lend lin3xk6_mid lin3xk6_root.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e525_tick lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_upper lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3xk6_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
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
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Theorem line_end_sizedN fl n CR v0 mm z (M:N->Z) fr qe (FbN:N) dm B0 ws l P0 zn (R:list run) (c:Q*tape) lo hi gs y g u bb s p v :
 let ka:=level n in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=farX e C (ka-4) in
 let wz0:=ws++lin3i42_end.tieRows l zn in let wz:=dm::wz0 in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3xs6_z_x07_site.lineStopV n CR v0 M mm fr qe ->
 lin3x03_root.atRefusalV n CR v0 FbN [] (B0 (rowsRuns ws (runsZ P0 zn R))) c ->
 lin3i42_end.presentAll P0 l zn ->
 lin3xs6_z_xk6_lend.guardsLN n CR v0 mm fl dm B0 fr qe wz0 lo hi ->
 length wz=3+z -> lin3f27_fold.liftP (length l) P0=T ->
 fl=(lin3f27_link.F1,bb) ->
 skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u -> length gs=5 ->
 Forall (lin3h100_zone.between T T) gs -> lin3h100_zone.between T (2*T+6) y ->
 (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) ->
 lin3e51_wakef.bchk (2*T+3) g=true -> lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) ->
 lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 ->
 lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) ->
 lin3e626_kind.suffix s p=den R 0inf -> (forall one,s<>lin3e626_kind.Swept one) ->
 lin3v17_lsize.handWin n v -> Cc+(2+v+f)<=p<=Cc+(2+v+f)+2 ->
 (forall q',lin3xs6_z_x07_lend.winV n CR v0 mm qe wz q' -> 2*T<=q'<=16*T) ->
 (M FbN<=p4 (lin3e769_width.upperLimit (level (S n)) (S z) false-7))%Z ->
 c0 -[tm]->+ c ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka T Cc e C f wz0 wz K Z1 Zc Pass H Pz Gd Len ET2 EF Etop Lg Gs Yb Yr Chk Wb Wr LB Sf NS HW Pw Fr Cap Start.
 assert (N4:4<=n) by (unfold ka,level in K;lia).
 pose proof (lin3v17_line.lift_top ka z (length wz) K Len) as ET. fold T in ET.
 destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _). cbv zeta in HT. fold T in HT.
 refine (lin3xs6_z_xk6_lend.line_endN n CR v0 mm fl dm B0 M fr qe FbN ws l P0 zn R c lo hi T gs y g u bb s p (jxOf n) (S z) (Wk (S n) (S z))
   N4 _ Pass H Pz Gd ET ET2 EF Etop ltac:(clear - HT;lia) Gs Yb Yr Chk Wb Wr LB Sf (lin3v05_end.ice_exp n ltac:(lia)) _ Cap Start).
 - fold wz0. fold wz. rewrite Len. clear - Zc. lia.
 - intros q' Wn. fold wz0 in Wn. fold wz in Wn. fold wz0. fold wz. rewrite Len,Lg.
   destruct (lin3xs6_z_v17_lsize.line_sizes n z v s p R q' K Z1 Zc HW (Fr q' Wn) Pw Sf NS) as (A1 & A2 & A3 & A4 & A5).
   fold ka T Cc in A1,A2,A3,A4,A5.
   split;[exact A1|]. split;[clear -A2;lia|]. split;[exact A3|].
   split;[replace (10+Z.of_nat (3+z)+2)%Z with (13+Z.of_nat z+2)%Z by lia;exact A4|exact A5].
Qed.
Definition lineRowsN n CR v0 mm z fr qe dm B0 (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (profile (level n) (S z)) in
 forall wz,RowsP wz -> exists lo hi bb fl,
  lin3xs6_z_xk6_lend.guardsLN n CR v0 mm fl dm B0 fr qe wz lo hi /\ length (dm::wz)=3+z /\ fl=(lin3f27_link.F1,bb) /\
  (forall q',lin3xs6_z_x07_lend.winV n CR v0 mm qe (dm::wz) q' -> 2*T<=q'<=16*T).
Theorem line_stepN n CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res mm fr qe dm x my RowsP (src dst0:Q*tape) :
 let ka:=level n in let T:=dP (profile ka (S z)) in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3xk6_root.lineMidN n CR v0 j x my RowsP ->
 lin3xs6_z_x07_site.lineStopV n CR v0 (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe ->
 lineRowsN n CR v0 mm z fr qe dm (rowB n j x my) RowsP ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3xs6_z_f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka T K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Mid Pass LR Start Run End.
 destruct (lin3xs6_z_ex6u_c_x06_line.line_open_ten26 n j Pr res src dst0 Odd K9 Op J Cert Lf Band HF Run End)
   as (FbN & kd & hd & v & len & st & r & X & b0 & c & Run1 & HP & _ & Tn).
 destruct (HWn kd hd (S v) len HP) as (v' & Ev & HW). apply eq_add_S in Ev. subst v'.
 pose proof (progress_trans _ _ _ _ Start Run1) as Start1.
 destruct (HF kd hd (S v) len HP) as (_ & v2 & Ev2 & _ & He1 & He2 & _). apply eq_add_S in Ev2. subst v2.
 destruct (Mid FbN kd v c Start1 He1 He2 Tn)
   as (ws & l & P0 & zn & R & c1 & gs & y & g & u & s & p & Run2 & Ref & Pz & Erows & ET2 & Etop & Lg & Gs & Yb & Yr & Chk & Wb & Wr & LB & Sf & NS & Pw).
 fold ka in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw. replace (ka-7) with z in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw by lia. fold T in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw.
 destruct (LR _ Erows) as (lo & hi & bb & fl & Gd & Len & EF & Fr). fold ka T in Fr.
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 destruct (line_end_sizedN fl n CR v0 mm z _ fr qe FbN dm (rowB n j x my) ws l P0 zn R c1 lo hi gs y g u bb s p v K Z1 Zc Pass Ref Pz Gd Len ET2 EF Etop Lg
   Gs Yb Yr Chk Wb Wr LB Sf NS HW Pw Fr (lin3v17_lsize.cap_line n (S z) FbN ltac:(unfold ka,level in K;lia) He)
   (progress_trans _ _ _ _ Start1 Run2)) as (dst & Run3 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|exact Nx].
Qed.
Theorem line_step_orbitN n m CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res mm fr qe dm x lc lt qs hc P g ws (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3xk6_root.midOrbitN n m j lc lt qs hc P g x ws -> lin3w09_root.rootPart n m CR v0 ->
 lin3xs6_z_x07_site.lineStopV n CR v0 (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe ->
 lineRowsN n CR v0 mm z fr qe dm (rowB n j x (S m)) (lin3xk6_root.midRowsN lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3xs6_z_f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Orb RP Pass LR Start Run End.
 exact (line_stepN n CR v0 z j Pr res mm fr qe dm x (S m) _ src dst0 K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn
   (lin3xk6_mid.line_midN n m CR v0 j lc lt qs hc P g x ws ltac:(clear - K9;unfold ka in K9;lia) J Cert Lf Orb RP) Pass LR Start Run End).
Qed.
Theorem pair_step_anyN n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m CR v0 j mm fr qe dm x lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xk6_root.midOrbitN (S n) m j lc lt qs hc P g x ws -> lin3w09_root.rootPart (S n) m CR v0 ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lineRowsN (S n) CR v0 mm (S z) fr qe dm (rowB (S n) j x (S m)) (lin3xk6_root.midRowsN lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3xs6_z_f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (line_step_orbitN (S n) m CR v0 (S z) j Pr res mm fr qe dm x lc lt qs hc P g ws src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) J Cert Lf Band HF HW Mid RP LPass LR Start Run Out).
Qed.
Theorem pair_step_lowN lowa lowb n0 z hh rc cb m CR v0 j mm fr qe dm x lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xk6_root.midOrbitN (S n) m j lc lt qs hc P g x ws -> lin3w09_root.rootPart (S n) m CR v0 ->
 lin3xs6_z_x07_site.lineStopV (S n) CR v0 (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) mm fr qe ->
 lineRowsN (S n) CR v0 mm (S z) fr qe dm (rowB (S n) j x (S m)) (lin3xk6_root.midRowsN lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 J Cert Lf Mid RP LPass LR Start Run Out.
 exact (pair_step_anyN n0 z _ _ m CR v0 j mm fr qe dm x lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP LPass LR Start Run Out).
Qed.
