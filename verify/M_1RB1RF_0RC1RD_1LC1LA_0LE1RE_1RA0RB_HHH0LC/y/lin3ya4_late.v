(* lin3ya4_late, by hand (stage lin3ya4): THE CHILD'S OCCUPIED ROOT AT C = 3 mod 4 OVER ANY ROW TWO, paid or not.
   lin3ya4_prop.head_occ_three has it for a paid row two.  At this root the child reads row two one call later (secondOut k (S C)), so row two has one turn more, at the date S finalCall C.
     TwoLate   : what row two has to give there (the twin of TwoRead);
     Rewind    : t turns of row two from its first date u, with the exact counter;
     late_gone : one turn more when marker 0 is gone;   late_two : TwoLate from Rewind and a slot;
     head_late : the head from the stop, the root slot (lin3xs6_z_w56_head.occ_bottom3) and TwoLate;
     enter_three : the entry into the occupied root for any row two, by lin3ya6_again.any_again (this is where the walk through row two before the root's turn is used).
   Nothing new on the tape.  Level a variable, no cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya4_prop lin3xs6_z_w56_head lin3xs6_z_w24_tight lin3xs6_z_w24_slot lin3w24_tight lin3w24_slot lin3w14_rewind lin3e331_unit lin3e663_drift lin3xs6_z_xf5_read lin3xs6_z_f80_f26_generic lin3ya6_again lin3ya6_three lin3ya6_one lin3xt2_site lin3xi2_seed lin3xi2_gone lin3x92_cap lin3x92_scan lin3xf5_mark lin3exv_edge lin3xu0_row lin3f56_lean lin3e664_prefix lin3e695_turn lin3e726_paid lin3e726_lean lin3e695_line lin3e716_turn lin3x05_slot lin3x05_one lin3w43_face lin3v06_coarse lin3v05_band lin3f16_older lin3x05_three lin3xt3_two lin3xs6_z_ex4_ostop lin3xs6_z_v23_chain lin3xs6_z_w37_chain lin3x05_guard lin3f27_fold lin3xs6_z_i06_rear lin3xv1_margin.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e437_six lin3e554_source lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_drop lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e718_object lin3e725_tag lin3e729_slots lin3e786_switch lin3e787_stop lin3f27_link lin3xs6_z_f27_link lin3xs6_z_f10_guard lin3xs6_z_f17_row lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker horizonX initialUpper upperP lastTurn p4 passGaps tollL.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation finalK k := (finalCall (rootDate k)).
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Definition TwoLate n (mg3:Z) fr3 : Prop :=
 let k:=level n in let P:=upperP k in rOK mg3 /\
 forall U y e,4*P+45<=y<=limit P+P+2 -> frontAt 21 (Pnx P) FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt mg3 (Pnx (Pnx P)) fr3 y' e' /\ y+P+3<=y'<=y+lin3xt3_two.twoGrow k+(Pnx P+3) /\
  den (secondOut k (S (rootDate k)) U) 0inf=obj (den U 0inf).
(* t turns from the first date u; g is spare room *)
Definition Rewind k u t g : Prop := let d:=secondD k in let r:=initialUpper k in let P2:=Pnx (upperP k) in
 forall w s,64<=w -> w+t*(P2+3)+u/2+2+g<=limit P2 -> rowAt 21 P2 false w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\ (frontAt 21 P2 FE y e \/ frontAt 21 P2 FV (S y) e) /\
  y+savedCount d r u (u/2) t=w+t*(P2+3)+u/2 /\ forall B,den (rearAfter d r u (u/2) t B) 0inf=obj (den B 0inf).
Section Row.
Variable (k:nat).
Hypothesis K : 7<=k.
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation P2 := (Pnx (upperP k)).
Lemma wide_p2 : 128<=P2 /\ 976<=upperP k.
Proof. pose proof (proj1 (regPL k 1 ltac:(lia))) as F. change (976<=upperP k) in F. split;[unfold Pnx;lia|exact F]. Qed.
Theorem rewind_row u t : horizonX k<=u -> 1<=t -> lin3xs6_z_f80_f26_generic.row_guards d r u (u/2) t -> Rewind k u t 0.
Proof.
 intros X T G. unfold Rewind. cbv zeta. intros w s Q L A. pose proof (proj1 wide_p2) as P8.
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (horizonX k) P8 (lin3e695_line.second_lined k K)
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 u (u/2) t ltac:(lia) X G false w s Q ltac:(change (dP d) with P2;lia) A) as (o & l & e & y & Run & M & Y & D).
 destruct t as [|t];[inversion T|]. exists o,l,e,y. split;[exact Run|]. split;[left;exact M|]. split;[change (dP d) with P2 in Y;lia|exact D].
Qed.
(* the same when the first turn starts from a full counter (a paid row two whose first marker is x/2) *)
Theorem rewind_layers u t : horizonX k<=u -> lin3xs6_z_w24_tight.layersOK d r u (u/2) (S t) -> Rewind k u (S (S t)) 0.
Proof.
 intros X (H & Hm & Keep & Fit & Sw). unfold Rewind. cbv zeta. intros w s Q L A. pose proof (proj1 wide_p2) as P8. set (h:=wideMarker d r u) in *.
 pose proof (lin3xs6_z_w24_tight.guards_saved d r P8 _ _ _ Sw) as Sv. rewrite Nat.mul_succ_l in L.
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r (horizonX k) P8 (lin3e695_line.second_lined k K)
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 (S u) h (S t) ltac:(lia) ltac:(lia) Sw false w s Q ltac:(change (dP d) with P2;lia) A) as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1).
 change (dP d) with P2 in Rw,Y. cbv iota in Rw,Y.
 destruct (lin3xs6_z_w24_tight.row_last d r (horizonX k) P8 (lin3e695_line.second_lined k K)
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 u (u/2) y1 e1 ltac:(lia) X H Keep Fit ltac:(lia) ltac:(change (dP d) with P2;fold h;lia) Rw) as (o2 & l2 & e2 & Run2 & End & I2).
 change (dP d) with P2 in End. fold h in End.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P2+3+(u/2-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split.
 - rewrite (lin3w14_rewind.saved_shift d r u (u/2) (S t)). fold h. rewrite Nat.mul_succ_l. lia.
 - intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
(* ONE TURN MORE, marker 0 gone *)
Theorem late_gone u t g h : horizonX k<=u -> 1<=t -> u+t=h -> 5<=h -> 1<=u -> Rewind k u t g -> lin3e663_drift.forced d r u -> lin3e695_turn.markedFrom d r u -> lin3f56_lean.clearOK d r u -> lin3exv_edge.spentMark d r h -> Rewind k u (S t) (g+h).
Proof.
 intros X T1 Eh H5 U1 Rw Fo Mk Cl (Ov & C64 & A0 & A1). pose proof (proj1 wide_p2) as P8.
 pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R. change (lin3xu0_row.rD k 0) with d in R. change (lin3xu0_row.rR k 0) with r in R.
 destruct (lin3xi2_gone.ap_room k 0 d r K R) as (Ar & Au). pose proof (plain_second k K) as Pl.
 pose proof (lin3xu0_row.row_rapid k 0 K ltac:(lia)) as Rp. change (lin3xu0_row.rD k 0) with d in Rp.
 assert (Z0:wideMarker d r h=0) by exact (lin3x92_cap.marker_gone d r h Ov).
 assert (Two:1<wideMarker d r (h-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h-1) 2 2);lia|lia|lia]).
 pose proof (emitted_tags d r (h-1) Pl) as Tg. replace (S (h-1)) with h in Tg by lia.
 assert (Sv:savedCount d r u (u/2) t=wideMarker d r (h-1)) by (destruct t as [|a];[inversion T1|];cbn [savedCount];f_equal;lia).
 pose proof (lin3e716_turn.digits_from d r 1 u (proj1 Pl) eq_refl Mk Fo h ltac:(lia)) as Dg.
 assert (Zh:wideMarker d r (h-1)<=h).
 { destruct (lin3e664_prefix.usable d r (h-1) (proj1 Pl)) as (Wm & _). pose proof (Nat.Div0.mul_div_le (h-1) 2). lia. }
 unfold Rewind. cbv zeta. intros w s Q L A. rewrite Nat.mul_succ_l in L.
 set (zz:=wideMarker d r (h-1)) in *.
 destruct (lin3xs6_z_xf5_read.gone_zeroL d r (horizonX k) 21 false h zz w 3 s ltac:(lia) P8 (lin3e695_line.second_lined k K)
   (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K) ltac:(lia) Z0 Two Tg Dg Q ltac:(change (dP d) with P2;lia) Ov) as (o1 & l1 & e1 & Run1 & M1 & D1).
 { intro Tl. refine (lin3x92_scan.zero_fee d r u h _ Pl Cl ltac:(lia) ltac:(lia) _ Z0 Tl _);[change (dP d) with P2;lia|].
   assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
   rewrite p4_eq. lia. }
 { exact A. }
 change (dP d) with P2 in M1. cbv iota in M1.
 destruct (Rw (w+P2+3+zz+0) e1 ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
 rewrite Sv in Y. exists (fun x=>o1 (o2 x)),(l1+l2),e2,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split.
 - cbn [savedCount]. rewrite Eh,Z0,Nat.mul_succ_l. lia.
 - intro B. cbn [rearAfter]. rewrite Eh,Sv,D1,D2. reflexivity.
Qed.
End Row.
Local Opaque rearAfter.
Lemma final_room n z : let k:=level n in k=z+7 -> finalCall (S (rootDate k))<=P0K k /\ rootDate k+4<=lastTurn k /\ rootDate k<=P0K k /\ 976<=upperP k /\ upperP k=8*P0K k+16.
Proof.
 intros k Kz. assert (K:7<=k) by lia. pose proof (proj2 (wide_p2 k K)) as F. pose proof (lin3xv1_margin.root_margin4 k ltac:(lia)) as M. cbv zeta in M. pose proof (lin3f16_older.last_small k) as L.
 assert (Mc:finalCall (S (rootDate k))<=S (rootDate k)) by (unfold finalCall;pose proof (Nat.Div0.mul_div_le (S (rootDate k)-12) 4);lia).
 split;[lia|]. split;[lia|]. split;[lia|]. split;[exact F|]. Local Transparent upperP. unfold upperP,Pnx,PK. Local Opaque upperP. lia.
Qed.
(* ROW TWO ONE CALL LATER, from its first date u (x or S x) and its slot v *)
Theorem late_two n z u v g : let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let h:=S (finalK k) in
 k=z+7 -> 12<=rootDate k -> rootDate k mod 4=3 -> x<=u -> u<=S x -> u+2<=h -> g<=h -> Rewind k u (S (h-u)) g -> lin3w24_slot.slotOK (Pnx (upperP k)) v ->
 (forall U,den (secondOut k (S (rootDate k)) U) 0inf=den (rowRuns d r u (S h) v U) 0inf) -> TwoLate n (21+botMg v)%Z (botFront FE v).
Proof.
 intros k d r x h Kz C12 M Xu Ux Uh Gh Rw Sl Out. assert (K:7<=k) by lia. destruct (final_room n z Kz) as (Fc & _ & _ & F976 & EP). fold k in Fc,F976,EP.
 rewrite (lin3x05_slot.final_next (rootDate k) C12 M) in Fc. fold h in Fc. set (P:=upperP k) in *.
 assert (P8:128<=Pnx P) by (unfold Pnx;lia). assert (R1:rOK 21) by (unfold rOK;lia). assert (R2:rOK (21+2)) by (unfold rOK;lia).
 unfold TwoLate. cbv zeta. fold k P. split;[pose proof (lin3f27_fold.botMg_bound v);unfold rOK;lia|]. intros U y e (Y1 & Y2) A.
 pose proof (plain_second k K) as Pl. fold d r in Pl.
 destruct (emitted_tags d r h Pl) as (Len & Tg). destruct (lin3e664_prefix.usable d r h (proj1 Pl)) as (Wm & _). pose proof (Nat.Div0.mul_div_le h 2) as Hm.
 set (c:=wideMarker d r h) in *. change (dP d) with (Pnx P) in Tg.
 pose proof (Nat.Div0.mul_div_le u 2) as Hu.
 assert (Big:Pnx P+P+2+limit P+4*h*(Pnx P+3)+20*Pnx P<=limit (Pnx P)).
 { assert (H8:8*h<=P) by lia. pose proof (Nat.mul_le_mono_r _ _ (4*P+11) H8) as H9. pose proof (Nat.mul_le_mono_r _ _ P F976) as H10. clear -H9 H10 F976 H8. unfold limit,Pnx. rewrite ?Nat.pow_2_r. lia. }
 assert (Tm:S (h-u)*(Pnx P+3)<=S h*(Pnx P+3)) by (apply Nat.mul_le_mono_r;clear;lia).
 destruct (gaps_front 21 (Pnx P) FE _ y e ltac:(lia) P8 Tg ltac:(lia) ltac:(rewrite Len;lia) A) as (e1 & E1 & M1). rewrite Len in M1. change (afterGaps FE c) with FE in M1.
 pose proof (gapAdj_le FE c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 destruct (Rw (y+c-gapAdj FE c) e1 ltac:(lia) ltac:(change (upperP (level n)) with P;fold k;change (upperP k) with P;lia) M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & Y & D2).
 fold k d r in Y,D2. change (upperP k) with P in M2,Y.
 assert (Sc:savedCount d r u (u/2) (S (h-u))=c) by (unfold c;cbn [savedCount];f_equal;lia). rewrite Sc in Y.
 assert (Y3:y2+gapAdj FE c=y+S (h-u)*(Pnx P+3)+u/2) by lia.
 assert (T3:3*(Pnx P+3)<=S (h-u)*(Pnx P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Sd:exists o l e3 q',lin3f79_base.StepOKL e2 o l e3 /\ frontAt (21+botMg v) (Pnx (Pnx P)) (botFront FE v) q' e3 /\ y2<=q'<=y2+3*Pnx P+9 /\ forall T,den (slotRuns (Pnx P) v T) 0inf=o (den T 0inf)).
 { assert (Q1:Z.to_nat (21-536870912)+(Pnx (Pnx P)+36)<=y2) by (change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);assert (PP:Pnx P=4*P+8) by (unfold Pnx;clear;lia);clear -PP Y3 T3 Adj Y1;lia). assert (Q2:y2+3*Pnx P+12<=limit (Pnx P)) by lia.
   destruct M2 as [M2|M2];[exact (lin3xs6_z_w24_slot.slot_from_E 21 (Pnx P) v y2 e2 R1 R2 P8 Sl Q1 Q2 M2)|exact (lin3xs6_z_w24_slot.slot_from_V 21 (Pnx P) v y2 e2 R1 R2 P8 Sl Q1 Q2 M2)]. }
 destruct Sd as (o3 & l3 & e3 & q3 & Run3 & M3 & W3 & D3).
 do 2 eexists. exists e3,q3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split.
 - split;[clear -Y3 T3 W3 Adj;unfold Pnx in *;lia|]. unfold lin3xt3_two.twoGrow. cbv zeta. fold k x P.
   assert (T4:S (h-u)*(Pnx P+3)+u/2<=S (finalK k-x)*(Pnx P+3)+x/2+(Pnx P+3)).
   { destruct (Nat.eq_dec u x) as [->|N].
     - replace (h-x) with (S (finalK k-x)) by (unfold h;lia). rewrite (Nat.mul_succ_l (S (finalK k-x))). lia.
     - assert (Eu:u=S x) by lia. rewrite Eu. replace (h-S x) with (finalK k-x) by (unfold h;lia).
       assert (S x/2<=x/2+1) by (change (S x) with (1+x);pose proof (Nat.div_mod_eq (1+x) 2);pose proof (Nat.div_mod_eq x 2);pose proof (Nat.mod_upper_bound (1+x) 2 ltac:(lia));pose proof (Nat.mod_upper_bound x 2 ltac:(lia));lia). lia. }
   clear -T4 Y3 W3. lia.
 - rewrite Out. unfold rowRuns,lin3e766_roll.afterPasses. replace (S h-u) with (S (h-u)) by lia. rewrite Sc,trailRuns_den,lin3e331_unit.markers,D2. change (dP d) with (Pnx P). rewrite D3. reflexivity.
Qed.
(* THE HEAD over it *)
From L3 Require Import lin3e705_end lin3v19_hbot.
Theorem head_late n z (TD:tailRel) hh cb mg3 fr3 : let k:=level n in k=z+7 -> 33<=cb<=4*PK k+9 -> lin3xs6_z_ex4_ostop.childStopOX n TD hh cb ->
 rootDate k mod 4=3 -> 12<=rootDate k -> contact4 k -> TwoLate n mg3 fr3 -> lin3xs6_z_w37_chain.childHeadX (fun _=>0) (fun _=>0) n TD hh (6*upperP k+18) cb mg3 fr3.
Proof.
 intros k Kz C0 Pass Mo C12 X4 (R3 & Two). assert (K7:7<=k) by lia. fold k in Two.
 destruct (final_room n z Kz) as (_ & Cq & Cs & F976 & EP). fold k in Cq,Cs,F976,EP. set (P:=upperP k) in *.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k P. set (q:=lastTurn k) in *. set (C:=rootDate k) in *.
 intros U h a t g R Fb Td Pay.
 destruct (Pass U h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I). fold k q C P in Run,Rw,Low,Up,I.
 set (uu:=turnsLeft (S n) hh) in *. pose proof (turns_small n hh) as U1. fold k uu in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-S C)<=P0K k+1) by lia. assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-S C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0 F976. nia. }
 destruct (lin3xs6_z_w56_head.occ_bottom3 k U 19 y e K7 C12 Mo X4 ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   ltac:(change (Z.to_nat (19-536870912)) with 0;fold P;unfold Pnx;clear -Low E4 F976 C0;lia) ltac:(fold P;lia) Rw) as (o2 & l2 & e2 & y2 & Path & Mg & Wy & I2). fold C P in Mg,Wy,I2.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (p4_nonneg _) Mg) as Mg21.
 destruct (Two U y2 e2 ltac:(clear -Low E4 C0 Wy Yhi;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). fold C in D3. unfold lin3xt3_two.twoGrow in W3. fold C P in W3.
 assert (EQ:S (q-C)*(P+3)=S (q-S C)*(P+3)+(P+3)) by (replace (S (q-C)) with (S (S (q-S C))) by lia;rewrite (Nat.mul_succ_l (S (q-S C)));reflexivity).
 assert (PP:Pnx P=4*P+8) by (unfold Pnx;lia).
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact R3|]. split;[exact M3|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,baseH. cbv zeta. fold k q C P uu. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy EQ W3;lia]|clear -Yhi Wy W3 PP;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P uu;clear -Up Wy EQ W3 PP;lia|].
 rewrite I,I2,D3. reflexivity.
Qed.
(* THE ENTRY, any row two *)
Theorem enter_three n : let k:=level n in 7<=k -> rootDate k mod 4=3 -> lin3x05_three.mergePrice k (rootDate k) -> contact4 k -> lin3w43_face.enterOcc n.
Proof.
 intros k K M Pr X4. pose proof (lin3x05_one.root_large k K) as C12.
 assert (O:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3w43_face.enter_from_date n K O). intros U c At.
 destruct (lin3ya6_three.three_left n _ _ c K M Pr X4 (lin3ya6_again.any_again k U K M C12) (match At with conj p1 (conj p2 _) => conj p1 (conj p2 Logic.I) end)) as (dst & R & L).
 exists dst. split;[exact R|]. unfold lin3xt2_site.leftAt in L. cbv zeta in L. fold k in L. unfold lin3x05_one.occAt. cbv zeta. fold k.
 rewrite (lin3x05_slot.mark_odd _ O). exact L.
Qed.
