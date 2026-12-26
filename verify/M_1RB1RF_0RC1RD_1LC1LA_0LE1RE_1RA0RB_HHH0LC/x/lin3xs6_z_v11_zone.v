(* lin3xs6_z_v11_zone: lin3v11_zone WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_zone. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e227_upper lin3e51_wakef lin3e525_tick lin3e572_start lin3e714_train lin3xs6_z_e714_train lin3e727_six lin3xs6_z_e727_six lin3e739_pay lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h100_zone lin3xs6_z_h100_zone lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i03_zone lin3xs6_z_i03_zone lin3i42_link lin3xs6_z_i42_link lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_loose lin3xs6_z_v11_loose.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e105_skel lin3e227_upper lin3e525_tick lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e727_six lin3xs6_z_e727_six.
From L3 Require Import lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e51_wakef lin3e739_pay lin3h97_link lin3xs6_z_h97_link.
From L3 Require Import lin3h100_zone lin3xs6_z_h100_zone lin3i42_link lin3xs6_z_i42_link lin3e739_pay lin3e572_start lin3i03_meter lin3i03_zone lin3xs6_z_i03_zone lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_zone.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Theorem met_top_rearG M n r T gs y g u (R:list run) c q b :
 let p:=2*T+3 in let C:=Pnx T in let qe:=q+length gs+3*T+9 in let gl:=Z.to_N (u-tollL C) in
 rOK r -> rOK (r+2) -> 128<=T -> Forall (between T T) gs ->
 between T (2*T+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between T (Pnx T) (g-bneed p) ->
 rN (g-bneed p)=3 ->
 64<=q -> Z.to_nat (r-536870912)+(T+40)<=q+length gs -> q+length gs+3*T+12<=limit T ->
 lin3xs6_z_v11_loose.looseRoomG (r+2) C qe -> looseBand C gl ->
 atGM M n r T (F1,b) q (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) c ->
 exists dst,c -[tm]->* dst /\ metAt M n (fun s=>funding (r+2+1) false (PEof C) (qe+C+3) (rN gl) s) (den R) dst.
Proof.
 intros p C qe gl R0 R2 L Gs Yb Yr Chk Wb Wr Q Q2 U Room Band At.
 assert (St:forall s,stateG r T (F1,b) q s -> exists ob len e,StepM s ob len e /\ funding (r+2) true C qe 3 e /\
   den (runsZ T ((gs++[sixGap T],Some y,Some g)::singleton C u) R) 0inf=ob (den (runsZ C (singleton C u) R) 0inf)).
 { intros s F. unfold stateG in F. cbn [fst snd fK sH] in F.
   destruct (entry_pair r T gs y g q b s R0 R2 L Gs Yb Yr Chk Wb Q Q2 U F) as (o & l & e & Run & V & D).
   fold p in V. rewrite Wr in V.
   exists o,l,e. split;[exact Run|]. split;[exact V|]. rewrite <-D. reflexivity. }
 destruct (met_step M n _ _ _ _ c St At) as (mid & Run1 & Sc).
 destruct (lin3xs6_z_v11_loose.met_read_looseG M n (r+2) C qe u R mid Room Band Sc) as (dst & Run2 & Rear).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact Rear].
Qed.
