(* lin3yb1_edge4 (stage lin3yb1), written by work/lin3yb1/gen_edge2.py from lin3ya0_z_xg2_sweep: THE STEP OF THE LINE WHOSE ROOT SPENDS ROW TWO (rows bumped, lin3yb1_mid2.line_midGO), with the sweep of lin3yb1_edge3.sweepV.  No level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e41_tow lin3e584_row lin3e93_sweep lin3ex6_mid lin3ex6_open lin3ex6u_c_x06_base lin3ex6u_c_x06_line lin3ex6u_c_x06_step lin3ex6u_c_x11_mid lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f85_top lin3xs6_z_f85_top lin3i22_rear lin3i25_band lin3i25_sizes lin3i42_end lin3r_rules lin3v05_band lin3v05_end lin3v11_zone lin3xs6_z_v11_zone lin3v17_lend lin3xs6_z_v17_lend lin3v17_line lin3v17_lopen lin3v17_lsize lin3xs6_z_v17_lsize lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3x11_step lin3xs6_z_x11_step lin3x21_open.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3x11_step lin3xs6_z_x11_step.
From L3 Require lin3xg2_call lin3xg2_midc.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg2_sweep.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
From L3 Require lin3yb1_mid2 lin3yb1_edge3 lin3xf3_root lin3x03_root lin3i38_root.
Local Notation bump := lin3i38_root.bump.
Local Notation sweepV := lin3yb1_edge3.sweepV.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation open_next := lin3ex6u_c_x06_step.open_next.
Theorem edge_line n m CR v0 z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res lc lt qs hc P g ws (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 lin3xg2_call.midOrbitG n m j lc lt qs hc P g ws ->
 lin3xf3_root.rootPartR n m CR v0 (bump ws) (bump (bump ws)) -> sweepV n CR v0 z (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Orb RP SW Start Run End.
 set (T:=dP (profile ka (S z))) in *. set (Cc:=Pnx T) in *.
 assert (N4:4<=n) by (clear - K9;unfold ka,level in K9;lia).
 pose proof (lin3yb1_mid2.line_midGO n m CR v0 j lc lt qs hc P g ws ltac:(clear - K9;unfold ka in K9;lia) J Cert Lf Orb RP) as Mid.
 destruct (lin3ex6u_c_x06_line.line_open_ten26 n j Pr res src dst0 Odd K9 Op J Cert Lf Band HF Run End)
   as (FbN & kd & hd & v & len & st & r & X & b0 & c & Run1 & HP & _ & Tn).
 destruct (HWn kd hd (S v) len HP) as (v' & Ev & HW). apply eq_add_S in Ev. subst v'.
 pose proof (progress_trans _ _ _ _ Start Run1) as Start1.
 destruct (HF kd hd (S v) len HP) as (_ & v2 & Ev2 & _ & He1 & He2 & _). apply eq_add_S in Ev2. subst v2.
 destruct (Mid FbN kd v c Start1 He1 He2 Tn)
   as (ws0 & l & P0 & zn & R & c1 & gs & y & gg & u & s & p & Run2 & Ref & Pz & Erows & ET2 & Etop & Lg & Gs & Yb & Yr & Chk & Wb & Wr & LB & Sf & NS & Pw).
 fold ka in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw. replace (ka-7) with z in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw by (clear - K;lia). fold T in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw.
 destruct (SW FbN ws0 l P0 zn R c1 Ref Pz Erows) as (Len & mid & q' & bb & Run3 & Win & At).
 set (wz:=ws0++lin3i42_end.tieRows l zn) in *. fold ka T in Win.
 pose proof (lin3v17_line.lift_top ka z (length wz) K Len) as ET. fold T in ET.
 destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _). cbv zeta in HT. fold T in HT.
 assert (L128:128<=T) by (clear - HT;lia).
 set (rr:=(10+Z.of_nat (length wz))%Z) in *.
 assert (ET':lin3f27_fold.liftP (length wz) (Pnx (upperP (level n)))=T) by exact ET.
 rewrite ET',ET2,Etop in At.
 destruct (lin3xs6_z_v17_lsize.line_sizes n z v s p R q' K Z1 Zc HW Win Pw Sf NS) as (A1 & A2 & A3 & A4 & A5).
 fold ka T Cc in A1,A2,A3,A4,A5.
 assert (Er:rr=(13+Z.of_nat z)%Z) by (unfold rr;rewrite Len;clear;lia).
 assert (R0:lin3xs6_z_f10_guard.rOK rr) by (unfold lin3xs6_z_f10_guard.rOK;clear - Er Zc;lia).
 assert (R2:lin3xs6_z_f10_guard.rOK (rr+2)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Er Zc;lia).
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 destruct (lin3xs6_z_v11_zone.met_top_rearG _ (S n) rr T gs y gg u R mid q' bb R0 R2 L128 Gs Yb Yr Chk Wb Wr
    A1 ltac:(rewrite Lg;clear - A2 Er;lia) ltac:(rewrite Lg;exact A3) ltac:(rewrite Lg,Er;exact A4) LB At)
   as (mid2 & Run4 & Rear).
 cbv zeta in Rear. rewrite Lg in Rear. fold Cc in Rear.
 pose proof (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run2 Run3) Run4) as RunA.
 destruct (lin3xs6_z_v17_lend.line_kind_next (rr+2+1) n (jxOf n) (S z) (Wk (S n) (S z)) s p R (PEof Cc) _ _ _ mid2 ltac:(clear - Er Zc;lia) N4
   (lin3v05_end.ice_exp n ltac:(clear - N4;lia)) Sf A5 (lin3v17_lsize.cap_line n (S z) FbN ltac:(clear - N4;lia) He)
   (progress_trans _ _ _ _ Start1 RunA) Rear) as (dst & Run5 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ RunA Run5))|exact Nx].
Qed.
Theorem edge_any n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m CR v0 j lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws ->
 lin3xf3_root.rootPartR (S n) m CR v0 (bump ws) (bump (bump ws)) -> sweepV (S n) CR v0 (S z) (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP SW Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (edge_line (S n) m CR v0 (S z) j Pr res lc lt qs hc P g ws src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) J Cert Lf Band HF HW Mid RP SW Start Run Out).
Qed.
Theorem edge_pair lowa lowb n0 z hh rc cb m CR v0 j lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws ->
 lin3xf3_root.rootPartR (S n) m CR v0 (bump ws) (bump (bump ws)) -> sweepV (S n) CR v0 (S z) (lin3v20_mid.midRows lt qs (bump ws)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 J Cert Lf Mid RP SW Start Run Out.
 exact (edge_any n0 z _ _ m CR v0 j lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid RP SW Start Run Out).
Qed.
