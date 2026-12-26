(* lin3xs6_z_ex6u_c_x07_step: lin3ex6u_c_x07_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_x07_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e226_space lin3e35_kap lin3e395_band lin3e41_tow lin3e584_row lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e93_sweep lin3ex6_mid lin3ex6_open lin3ex6u_c_x03_mid lin3ex6u_c_x06_base lin3ex6u_c_x06_line lin3xs6_z_ex6u_c_x06_line lin3ex6u_c_x06_step lin3f01_site lin3f85_top lin3xs6_z_f85_top lin3i22_rear lin3i25_band lin3i25_sizes lin3r_rules lin3v05_end lin3v17_child lin3xs6_z_v17_child lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild lin3v20_mid lin3v22_step lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3x03_mid lin3x07_site lin3xs6_z_x07_site lin3x07_step lin3xs6_z_x07_step lin3x21_open.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e696_law lin3e93_sweep.
From L3 Require Import lin3e699_guard lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e786_switch lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e35_kap lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3x07_step lin3xs6_z_x07_step.
From L3 Require Import lin3ex6u_c_x07_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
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
Theorem line_stepV26 n CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res mm fr qe RowsP (src dst0:Q*tape) :
 let ka:=level n in let T:=dP (profile ka (S z)) in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3x03_mid.lineMidV n CR v0 j RowsP ->
 lin3xs6_z_x07_site.lineStopV n CR v0 (fun FbN=>lin3e395_band.initial_width (S n) FbN) mm fr qe ->
 lineRowsV n CR v0 mm z fr qe RowsP ->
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
 destruct (LR _ Erows) as (lo & hi & bb & Gd & Len & EF & Fr). fold ka T in Fr.
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 destruct (line_end_sizedV n CR v0 mm z _ fr qe FbN ws l P0 zn R c1 lo hi gs y g u bb s p v K Z1 Zc Pass Ref Pz Gd Len ET2 EF Etop Lg
   Gs Yb Yr Chk Wb Wr LB Sf NS HW Pw Fr (lin3v17_lsize.cap_line n (S z) FbN ltac:(unfold ka,level in K;lia) He)
   (progress_trans _ _ _ _ Start1 Run2)) as (dst & Run3 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|exact Nx].
Qed.
