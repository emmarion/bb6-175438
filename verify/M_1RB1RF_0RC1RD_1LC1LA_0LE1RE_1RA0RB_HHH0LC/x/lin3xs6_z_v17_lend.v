(* lin3xs6_z_v17_lend: lin3v17_lend WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v17_lend. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e584_plan lin3e626_kind lin3e727_six lin3xs6_z_e727_six lin3e756_step lin3e769_width lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3i03_meter lin3i08_kind lin3i22_rear lin3i44_rear lin3xs6_z_i44_rear lin3r_rules lin3v11_enter lin3xs6_z_v11_enter lin3v11_rear lin3xs6_z_v11_rear.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3v17_lend.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Lemma line_kind_next (r:Z) n j i (B:lin3e756_step.sizes) s p (R:list run) Pc qf b M (c:Q*tape) :
 (1<=r<=r)%Z -> 4<=n -> lin3i22_rear.iceExp (S n) j ->
 lin3e626_kind.suffix s p=den R 0inf ->
 match s with
 | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) j i false Pc qf p
 | _ => lin3i08_kind.endKind n i false B R Pc qf
 end ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[tm]->+ c ->
 lin3i03_meter.metAt M (S n) (fun s0=>lin3xs6_z_e727_six.funding r false Pc qf b s0) (den R) c ->
 exists dst,c -[tm]->+ dst /\ lin3i22_rear.nextAt n i false B dst.
Proof.
 intros Rr N2 (J1 & J2 & J3) Sf EA Cap Start At.
 destruct s as [one| | |].
 - exact (lin3xs6_z_v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - exact (lin3xs6_z_v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - exact (lin3xs6_z_v11_rear.kind_nextA r M n i false B R Pc qf b c ltac:(lia) EA Cap Start At).
 - destruct EA as (Ee & I0 & I7 & Q16 & Room & Q66 & HP & E1 & E2 & E3 & Al & Aff).
   change (lin3e769_width.upperLimit (level (S n)) i false) with (lin3e584_plan.altitude (level (S n)) (S i)) in Cap.
   pose proof (lin3xs6_z_i44_rear.met_releaseR r _ M (S n) Pc qf b R c ltac:(lia) Q16 Cap At) as MR.
   destruct (lin3xs6_z_v11_enter.ice_enterG r (S n) Pc qf _ b R c j _ i ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) ltac:(unfold level;lia) Start
     Room Q66 Sf MR J1 J2 J3 HP E1 E2 E3 Al I0 I7 Aff (le_n _)) as (gd & src & Run & After & W).
   exists src. split;[exact Run|]. right. do 2 eexists. exact (conj After W).
Qed.
