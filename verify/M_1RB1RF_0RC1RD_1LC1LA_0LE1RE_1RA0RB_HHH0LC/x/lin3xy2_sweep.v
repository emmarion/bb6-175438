(* lin3xy2_sweep (stage lin3xy2), written by work/lin3xy2/gen_step.py from lin3ya0_z_xg2_sweep: the line step over the orbit with a map (lin3xy2_mid), the sweep as a hypothesis.  No level, no step bound. *)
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
From L3 Require Import lin3b2_rle lin3xy2_mid.
From L3 Require lin3e395_band lin3xs6_z_i44_tape lin3w09_root lin3f27_link.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation open_next := lin3ex6u_c_x06_step.open_next.
(* INTERFACE: what a sweep has to give, for a map B and z+3 rows in all *)
Definition sweepM (n m z:nat) (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in
 forall (FbN:N) l P0 zn (R:list run) (c:Q*tape),
 lin3w09_root.callEnd n m FbN [] (B (runsZ P0 zn R)) c -> lin3i42_end.presentAll P0 l zn -> RowsP (lin3i42_end.tieRows l zn) ->
 exists (dst:Q*tape) q' bb,c -[tm]->* dst /\ 2*T<=q'<=16*T /\ lin3xs6_z_i44_tape.atGM (lin3e395_band.initial_width (S n) FbN) (S n) (10+Z.of_nat (3+z)) (lin3f27_fold.liftP (3+z) (Pnx (upperP (level n))))
  (lin3f27_link.F1,bb) q' (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) dst.
Theorem line_step_sweepM n m z j (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 Nat.even n=false -> 9<=ka<=ka -> lin3ex6u_c_x06_base.openLevel ka -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j -> liftsAt ka ->
 lin3i25_band.irrBand n res -> lin3v17_lopen.handFacts n Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin n v) ->
 midOrbitM n m j lc lt qs hc P g B ->
 sweepM n m z B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM n Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka K Z1 Zc Odd K9 Op J Cert Lf Band HF HWn Orb SW Start Run End.
 set (T:=dP (profile ka (S z))) in *. set (Cc:=Pnx T) in *.
 assert (N4:4<=n) by (clear - K9;unfold ka,level in K9;lia).
 pose proof (line_midM n m j lc lt qs hc P g B ltac:(clear - K9;unfold ka in K9;lia) J Cert Lf Orb) as Mid.
 destruct (lin3ex6u_c_x06_line.line_open_ten26 n j Pr res src dst0 Odd K9 Op J Cert Lf Band HF Run End)
   as (FbN & kd & hd & v & len & st & r & X & b0 & c & Run1 & HP & _ & Tn).
 destruct (HWn kd hd (S v) len HP) as (v' & Ev & HW). apply eq_add_S in Ev. subst v'.
 pose proof (progress_trans _ _ _ _ Start Run1) as Start1.
 destruct (HF kd hd (S v) len HP) as (_ & v2 & Ev2 & _ & He1 & He2 & _). apply eq_add_S in Ev2. subst v2.
 destruct (Mid FbN kd v c Start1 He1 He2 Tn)
   as (l & P0 & zn & R & c1 & gs & y & gg & u & s & p & Run2 & Ref & Pz & Erows & ET2 & Etop & Lg & Gs & Yb & Yr & Chk & Wb & Wr & LB & Sf & NS & Pw).
 fold ka in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw. replace (ka-7) with z in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw by (clear - K;lia). fold T in ET2,Etop,Gs,Yb,Chk,Wb,Wr,LB,Pw.
 destruct (SW FbN l P0 zn R c1 Ref Pz Erows) as (mid & q' & bb & Run3 & Win & At).
 set (len0:=3+z) in *. assert (Len:len0=3+z) by reflexivity. fold ka T in Win.
 pose proof (lin3v17_line.lift_top ka z (len0) K Len) as ET. fold T in ET.
 destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _). cbv zeta in HT. fold T in HT.
 assert (L128:128<=T) by (clear - HT;lia).
 set (rr:=(10+Z.of_nat (len0))%Z) in *.
 assert (ET':lin3f27_fold.liftP (len0) (Pnx (upperP (level n)))=T) by exact ET.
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
Theorem pair_step_anySM n0 z (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) res m j lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3i25_band.irrBand (S n) res -> lin3v17_lopen.handFacts (S n) Pr ->
 (forall kd hd y len,Pr kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v) ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 sweepM (S n) m (S z) B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3f85_top.endStateM (S n) Pr res dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid SW Start Run Out.
 assert (Odd:Nat.even (S n)=false).
 { assert (E:S n=4*(k/4-1)+1).
   { pose proof (Nat.div_mod k 4 ltac:(lia)) as D. unfold k,level in *. lia. }
   rewrite E. rewrite Nat.add_1_r,Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 assert (K1:level (S n)=S z+7) by (unfold k,level in *;lia).
 exact (line_step_sweepM (S n) m (S z) j Pr res lc lt qs hc P g B src dst0 K1 ltac:(lia) ltac:(lia) Odd
   ltac:(unfold k,level in *;lia) (open_next n0 K4 Lf) J Cert Lf Band HF HW Mid SW Start Run Out).
Qed.
Theorem pair_step_lowSM lowa lowb n0 z hh rc cb m j lc lt qs hc P g (B:list run->list run) (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 sweepM (S n) m (S z) B (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc (Band & HF & HW) K17 J Cert Lf Mid SW Start Run Out.
 exact (pair_step_anySM n0 z _ _ m j lc lt qs hc P g B src dst0 Ek K4 Z1 Zc Band HF HW K17 J Cert Lf Mid SW Start Run Out).
Qed.
