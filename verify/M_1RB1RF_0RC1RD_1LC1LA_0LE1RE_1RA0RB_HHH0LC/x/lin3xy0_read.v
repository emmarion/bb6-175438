(* lin3xy0_read, by hand (stage lin3xy0): ONE EXTRA VISIT OF A ROW WHOSE MARKER 0 IS GONE.
   gone_scan : a row whose last date is raised from m to S m, with nothing saved at m (lin3exv_edge.spentMark): one turn that saves nothing, then the old turns (lin3v13_scan.guardsV); arrival at the slot on KE, or on KV one further.
               First date u and marker count h are free: h = u/2 for a paid row, u = S x and h = x/2 for a row that leans at x.
   Register only (StepM): no level, no row index, no slot. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xs6_z_xf5_scan lin3xs6_z_v13_scan lin3v13_scan lin3x92_scan lin3x92_cap lin3xf5_mark lin3exv_edge lin3e716_turn lin3h97_row lin3f56_lean lin3e725_tag lin3e716_iter lin3e716_rear lin3ya8_z_xt2_read lin3xs6_z_i42_link lin3f27_link lin3xs6_z_f10_guard lin3w36_row lin3e93_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e727_six lin3xs6_z_e727_six lin3e716_rear lin3e93_sweep lin3f27_link lin3xs6_z_f10_guard lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker.
Local Notation AP := lin3e9_unit.AP.
Local Transparent rearAfter savedCount.
Theorem gone_scan d r u h m a mg fr q s : let P:=dP d in let c:=savedCount d r u h (S a) in
 rOK mg -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m ->
 u+S a=m -> lin3v13_scan.guardsV d r u h (S a) -> lin3e725_tag.pricesFit d r m c -> 1<c -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 fr<>FV -> 64<=q -> q+S (S a)*(P+3)+h+2<=limit P -> stateG mg P (fr,3) q s ->
 exists o l e y,StepM s o l e /\ lin3ya8_z_xt2_read.arrives P mg y e /\ y=q+S (S a)*(P+3)+h /\ forall B,den (rearAfter d r u h (S (S a)) B) 0inf=o (den B 0inf).
Proof.
 intros P c R0 Big Pl Ok Cl Dg Em Gd Pf C1 T0 (Ov & C64 & _ & _) Nf Q Hi H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia). assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv. fold c in Sv. pose proof Ok as (_ & Lu & _ & Mid & Lean). rewrite (Nat.mul_succ_l (S a)) in Hi|-*.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s) by (unfold fb,stateG in *;cbn [fst snd] in H;destruct fr;[exact H|exact H|congruence]).
 destruct (lin3xs6_z_xf5_scan.gone_zero d r u mg fb m c q 3 s R1 ltac:(fold P;lia) Lu Mid Lean ltac:(lia) W0 C1 Pf Dg Q ltac:(fold P;lia) Ov
   ltac:(intro Tl;refine (lin3x92_scan.zero_fee d r u m (q+P+1) Pl Cl ltac:(lia) ltac:(lia) ltac:(fold P;lia) W0 Tl _);rewrite p4_eq;unfold P in *;lia) M0) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold P in M1.
 destruct (lin3xs6_z_v13_scan.rewind_v d r u Ok mg u h (S a) R1 (le_n _) Gd false (q+P+3+c) e1 ltac:(lia) ltac:(fold P c;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P c in Sz,M2. exists (fun B=>o1 (o2 B)),(l1+l2),e2,y. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split.
 { unfold lin3ya8_z_xt2_read.arrives. destruct ((match a with 0=>negb false | S _=>true end) && lin3v13_scan.tightAt d r u h)%bool;cbn [lin3xs6_z_v13_scan.endF] in M2;[right|left];exact M2. }
 split;[lia|]. intro B. change (rearAfter d r u h (S (S a)) B) with (putRear d r (u+S a) c (rearAfter d r u h (S a) B)). rewrite Em,D1,D2. reflexivity.
Qed.
