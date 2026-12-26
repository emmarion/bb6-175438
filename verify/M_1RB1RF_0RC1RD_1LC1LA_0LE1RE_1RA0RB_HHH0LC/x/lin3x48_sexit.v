From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e126_foldz lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e35_kap lin3e368_origin lin3e36_res lin3e699_guard lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e709_walk lin3e712_rest lin3e714_train lin3e77_real lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f02_last lin3f02_site lin3f10_guard lin3f11_child lin3f79_base lin3m2_ahalf lin3v07_marg lin3v07_mpass lin3v07_osite lin3v07_series lin3v07_zero lin3x04_pass lin3x04_stop lin3x48_gchain lin3x48_gstop lin3x48_law lin3x48_switch.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3m2_ahalf lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e709_walk lin3f01_site lin3f02_site lin3f10_guard lin3e707_cost lin3e213_train lin3e216_room lin3e77_real lin3e126_foldz lin3e17_law lin3e714_train lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass lin3x48_gstop lin3x48_gchain.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Transparent trailIndex upperP.
Definition tailDataS n q rear (h a t:nat) (g:N) (R:list run) : Prop :=
 let ka:=level n in let k:=18+4*q in let d:=3+2*(q+2) in let p:=2*PK ka+2 in
 h=S (S k) /\ a=trailIndex ka h /\ t=S (S d) /\
 exists rest, (p4 (upperP ka)<=Z.of_nat rest)%Z /\
  den R 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den (trailRuns (previousGaps ka q) rear) 0inf /\
  lin3v07_mpass.shortPrice ka g rest /\ lin3v07_osite.shortPriceO ka g rest /\
  rN (N.of_nat rest-bneedG p)=3 /\ rN (N.of_nat rest-lin3v07_zero.bnE p)=3.
Definition tdS n : tdT := tailDataS n (lastTurn (level n)).
Theorem site_law_switch n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3x48_switch.switchTwo k q -> siteLawG n (tdS n).
Proof.
 intros k q K Four B U c Site.
 destruct (lin3x48_switch.site_switch_bandX n U c K B Site) as (mid & Run & X). fold k q in X.
 destruct X as (g & rest & Rt & L6 & Rp & HR & At & SP & SPO & RG & RE).
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (turn_facts n q (room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (last_room n K) as Room. fold k q in Room,I0.
 set (h:=S (S (18+4*q))) in *. set (a:=trailIndex k h) in *.
 assert (Xi:firstIndex false h=i0K k+a).
 { unfold a,h,trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) h a (S (S (3+2*(q+2)))) g Rt mid E One Xi ltac:(unfold h;lia) At) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,(S (S (3+2*(q+2)))),g,Rt. split;[|split;[exact L6|exact F]].
 unfold tdS,tailDataS. fold k q. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 exists rest. split;[exact Rp|]. split;[exact HR|]. split;[exact SP|]. split;[exact SPO|]. split;[exact RG|exact RE].
Qed.
Theorem trail_exit_switch n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3x48_switch.switchTwo k q -> Nat.even (turnsLeft (S n) (20+4*q))=true ->
 trailExitG n (tdS n) (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B Ue. unfold trailExitG. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+2).
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Test. rewrite (lin3x48_switch.switch_two_stop _ _ B) in Test.
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (last_room n K7) as Room2. fold k q in Room2.
 destruct (turn_facts n q Room) as (_ & J & _).
 unfold tdS,tailDataS in TD. fold k q in TD. cbv zeta in TD. fold p in TD.
 destruct TD as (Eh & Ea & Et & rest & Rp & HR & SP & _ & ResG & _).
 destruct SP as (Ev & Cg & Bc & Clo & Chi). fold p in Bc,Clo,Chi.
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad).
 set (d:=3+2*(q+2)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh2:h=20+4*q) by lia. subst t.
 destruct (lin3v07_series.short_series n q g Room Room2 En Bad Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. fold d in Ser,Sm,N0. replace (18+4*q+2) with h in Ser,Sm,N0,Xa,A4 by lia. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u).
 assert (Eb:b=true) by (unfold b,lastSide,u;rewrite Eh2,Ue;reflexivity).
 destruct (lin3f02_site.four_single n K4) as (Evm & Lc).
 destruct (lin3e705_end.turns_spec (S n) h N0) as (_ & Cnt). fold u in Cnt. rewrite Lc in Cnt.
 assert (Sm2:2*S (S d)+2*u<=cntA (S n) false+2) by (unfold d in *;lia).
 assert (U4:4<=u) by (unfold u;rewrite Eh2;exact (lin3x04_stop.turns_any n (k-7) (20+4*q) ltac:(unfold k in *;lia) (le_n _))).
 destruct (child_entered n h a (S (S d)) g R Fb K7 K4 Ser ltac:(lia) U4 Sm2 Pay Cg)
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Eb in Mg,Cc,Sz.
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Ub:u<=P0K k) by lia. assert (Tb:S (S d)<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Lim:w0+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. nia. }
 assert (Qc:w0+p<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. nia. }
 pose proof (small_cost (P0K k) w0 ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (w0+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) (p-1) ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 (p-1) (upperP k) ltac:(unfold p;lia)) as Cu.
 assert (R4:rN g<4) by (unfold rN;lia).
 assert (Cc3:c=0 \/ c=2 \/ c=4).
 { destruct Cc as [->|(_ & ->)];unfold rN in *;apply Nat.even_spec in Ev;destruct Ev as (v & Hv);
   [rewrite Hv in *;lia|rewrite Hv,Nat.mul_comm,Nat.Div0.mod_mul;lia]. }
 destruct (lin3v07_marg.short_word 18 (upperP k) p 1 w0 c e (N.of_nat rest)
   ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
   ltac:(lia) ltac:(lia) Bc ltac:(lia) Cc3 Mg) as (e2 & E & Mf).
 rewrite ResG in Mf.
 split;[exact Eh2|].
 exists e2,(w0+p+2),3,XK. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3x48_law.vshort_okL _ _ _ _ E))|].
 split;[exact Mf|]. split;[left;reflexivity|].
 split;[clear -Sz Tb PKe;unfold p,d in *;lia|].
 rewrite I,HR. replace (2*PK k+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
 rewrite Nat2N.id. reflexivity.
Qed.
