(* lin3exk_row (exploration): the ROW LIFT of the shorter child in the whole band 352 X < 15 A <= 472 X at the root scale (twin of lin3xd0_row.short_row, 360..412, and of lin3e777_slot.row_switch, row three).  Any frame, any row whose last paid contact is in the band. *)
From BusyCoq Require BB62.
From L3 Require lin3exk_contact lin3xd0_row lin3e775_law lin3e775_slot lin3e777_child lin3e777_slot lin3e0_fastphi lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e776_enough lin3xd0_contact.
From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured.
Unset Lia Cache.
Unset Nia Cache.

Local Open Scope Z_scope.
Local Notation priceSeek := lin3e775_law.priceSeek.
Local Notation shortToken := lin3e775_walk.shortToken.
Local Notation shortCost := lin3e775_walk.shortCost.
Definition band P x : Prop := lin3e775_law.overPrice P x /\ lin3e777_child.switchBand P x.
(* the row lift: any row whose last paid contact lies in the band and whose fee holds one frozen word *)
Theorem switch_row ka w r rs g R :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> lin3xd0_row.shortScan d r rs -> x mod mZ (dh d)=dc d -> band P x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (lin3e775_slot.shortBack P x g R).
Proof.
 intros d P x K Scan Md [High Band] Fee X Y s n Sn E B l F.
 pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (lin3xd0_row.cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD.
 pose proof (lin3exk_contact.root_child ka x a b (ue (dcl d)) K Md E0 High CD Band) as St.
 change (PL ka 1) with P in St. unfold lin3e775_slot.shortBack.
 destruct (priceSeek P x) as [[u T] v]. destruct St as [(L & _ & _ & _ & _ & V6 & _) Sh].
 pose proof Sh as (i & m & Bill & _).
 pose proof (lin3e775_budget.small_cost P (P+(P-u)) u T i m ltac:(clear - L;lia) Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost (P+(P-u)) u T<=Z.of_N g-4) by (clear - Small Fee;lia).
 destruct (lin3e775_path.reach_walk P s n Y _ Bs a b _ u T v Cr (proj2 L) V6 Sh g l R Hg Room) as (Ge & Tok & Run).
 set (q:=(P+(P-u))%nat) in *.
 exists (Z.to_N v::Bs),(Z.to_N (shortToken q u T)),
   (sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q u T))::R). split.
 - cbn [btoks ls flat_map]. rewrite denZ_cons,denA_some by (pose proof (proj1 Reg);lia).
   exact Run.
 - split;[exact Ge|]. split;[lia|].
   replace (Z.to_N (shortToken q u T)-2)%N with (Z.to_N (shortToken q u T-2)) by lia.
   set (W:=sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q u T))::R).
   assert (EX0:X=Z.of_N (bigToken s n)) by (unfold bigToken;clear - E;lia).
   rewrite EX0,N2Z.id.
   pose proof (restore_row P r rs s n Bs (Z.to_N v) (trailRuns [Z.to_N (shortToken q u T-2)] W) Labels) as RR.
   rewrite trailRuns_den in RR. rewrite gapsR_cons. refine (eq_trans RR _).
   unfold restored. rewrite !denZ_cons. fold W. cbn [runsZ runsA runsB].
   rewrite !trailRuns_den,trailR_app.
   replace (Z.to_N v-2)%N with (Z.to_N (v-2)) by lia. reflexivity.
Qed.
