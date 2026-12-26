From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_room lin3e227_upper lin3e230_cost lin3e257_div lin3e261_birth lin3e271_full lin3e274_return lin3e281_clear lin3e288_class lin3e288_reserve lin3e297_interval lin3e297_saved lin3e297_threshold lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e536_block lin3e536_flow lin3e537_cross lin3e551_read lin3e552_scan lin3e558_quiet lin3e566_core lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_nine lin3e572_short lin3e583_block lin3e583_lift lin3e619_balance lin3e619_guard lin3e619_place lin3e626_kind lin3e630_odd lin3e630_seed lin3e638_slots lin3e640_stop lin3e93_sweep lin3h12_route lin3h28_place lin3h40_route lin3h42_rect lin3h50_bridge lin3h50_lift lin3h69_last lin3i32_tok.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h12_route lin3e41_tow lin3e281_clear.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e306_gap lin3e526_scan lin3e288_class lin3e288_reserve lin3e537_cross lin3e271_full lin3e20_zone lin3e34_tr lin3e525_tick lin3h28_place lin3e297_interval lin3e297_threshold lin3e216_room lin3e214_end lin3e213_train lin3e230_cost lin3e227_upper lin3e257_div lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h40_route lin3h42_rect lin3e583_block lin3e583_lift lin3e570_row lin3e570_slots lin3e570_lift lin3e566_core lin3e551_read lin3e558_quiet lin3h50_bridge lin3h50_lift.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3h42_rect.rowRect.
From L3 Require Import lin3e570_quiet lin3e572_short lin3e551_read lin3e558_quiet lin3e552_scan lin3e227_room lin3e288_class lin3i32_tok.
Local Open Scope nat_scope.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation routeGate := lin3e583_lift.routeGate.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation savedWord := lin3e619_balance.savedWord.
Theorem odd_fourD d r h G z (a:bool) (p y:nat) t (b:bool) (e g:nat) v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAtD (Pnx (dP d)) (sentAt d r h G) a p y t b e g v ->
 exists w,routeActionsD (dP d) (rowIn d r) h 4 a p y z b e g w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (lin3e630_odd.odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transferD d _ _ _ _ _ a p y t b e g v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w. split.
 - apply (lin3h12_route.actions_joinD _ _ 3 h 1 _ _ _ _ a p y s _ _ _ _ (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))).
   exists b,e,g,w. split;[exact U|]. repeat split;reflexivity.
 - replace (h+4) with (S (h+3)) by lia.
   pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
   exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Lemma long_gate d r (G:N) :
 let P:=dP d in let C:=Pnx P in
 RegA P -> routePaid d r 0 -> (tollL C+4100+9*p4 (S C)<=Z.of_N G)%Z ->
 routeGate d r 5 G /\ (4100<=sentAt d r 5 G-tollL C)%Z /\
 (Z.of_N G-9*p4 (S C)<=sentAt d r 5 G<=Z.of_N G+p4 P)%Z.
Proof.
 intros P C R [F L] HG.
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 pose proof (lin3e297_saved.saved_bounds P G (rowPrice d r 5) (rowPrice d r 6) R X W J) as M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (lin3e297_interval.bill_interval P (rowPrice d r 8) (feeAt d r 5) R (proj1 L) (proj1 (proj2 L))) as Bi.
 fold C in Bi. rewrite p4plus in M. rewrite <-p4_eq in U.
 pose proof (four_pos (S C)) as PC. fold P in U.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as TC.
 change (localDate 0) with 5 in L. change (5+3) with 8 in L.
 assert (ES:sentAt d r 5 G=(thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6))-
    lin3e257_div.bill P (rowPrice d r 8) (feeAt d r 5)/15)%Z) by reflexivity.
 split;[|rewrite ES;lia].
 split;[exact F|]. split;[exact L|]. change (0<=thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6)))%Z. lia.
Qed.
Lemma long_seed (f:ldat) (u:Z) (t:nat) :
 RegA (dP f) -> LvD f -> dP f+dP f+7<=t -> (p4 t<=3*(u-tollL (dP f)))%Z -> seedRoom f u.
Proof.
 intros R D Ht Hu.
 destruct (lin3h28_place.long_ready (dP f) (dM f) t (u-tollL (dP f)) R (max_width f D) Ht Hu) as [A B].
 pose proof (proj2 (costs_positive (dP f) (proj1 R))). split;lia.
Qed.
Lemma rect_less e W x U K U' K' : U'<=U -> K'<=K -> rowRect e W x U K -> rowRect e W x U' K'.
Proof.
 intros HU HK (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 split;[intros u Hu;apply Hin;lia|]. split;[|exact Hcert].
 intros u k v A B C. apply Htest;lia.
Qed.
Section Merged.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Lemma in_x u : u<=U -> g u=x u.
Proof. intro H. symmetry. exact (lin3h50_bridge.rect_input f W x U K R u H). Qed.
Definition pairRow (u:Z) : lst :=
 ([g 1],sixGap P,Some (lin3e271_full.train_cost P (g 0) (g 1)),Some (savedWord P (g 0) u)).
Theorem merged_ready (u:Z) (t:nat) :
 5<=P -> P+P+7<=t -> t+3<=Pnx P -> (p4 t<=3*(u-tollL P))%Z -> (u-tollL P<=96*p4 t)%Z ->
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 readyPair P (g 0) (g 1) u=[lvOf P (pairRow u)] /\
 present f r 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (pairRow u) a)]).
Proof.
 intros P5 T1 T2 Lo Hi.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Sd:seedRoom f u) by exact (long_seed f u t HR HD T1 Lo).
 pose proof (lin3h50_bridge.rect_lone f W x U K R) as LA.
 pose proof (lin3h50_bridge.rect_fund f W x U K R 1 ltac:(lia) ltac:(change (1/2) with 0;lia)) as [B1 _].
 change (rowList f r 1) with (@nil Z) in B1.
 pose proof (lin3h69_last.last_placed f W x t (Z.to_N (u-tollL P)) (rect_less f W x U K 2 1 ltac:(lia) ltac:(lia) R)
   P5 LA (conj T1 T2) ltac:(lia) ltac:(lia)) as Cr.
 cbv zeta in Cr. rewrite lin3h69_last.pl_form in Cr.
 rewrite <-(in_x 0 ltac:(lia)) in Cr. rewrite <-(in_x 1 ltac:(lia)),<-(in_x 2 ltac:(lia)) in Cr.
 pose proof (lin3h40_route.carriesR_short _ _ _ _ _ Cr) as Sh.
 destruct Cr as (_ & (S0 & H41 & (Ro & Th & _)) & _).
 split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[reflexivity|].
 split;[|split;[exact S0|]].
 - apply (lin3e638_slots.armed_present f r u (lastPaid P (g 2) [g 1])).
   split;[exact HR|]. split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[exact S0|].
   split;[reflexivity|].
   exact (proj1 (lin3e619_guard.pair_route f (g 0) (g 1) _ HR LA B1) Ro).
 - exists f,(@nil ldat),(pairRow u),(@nil lst). split;[reflexivity|]. split;[exact Sh|].
   split;[reflexivity|]. split;[reflexivity|]. intro a. reflexivity.
Qed.
Theorem merged_paid (u:Z) (pk:nat) (a:N) :
 present f r 2 (readyPair P (g 0) (g 1) u) -> scanned f (g 2) [g 1] ->
 payBand pk (S (Pnx P)) (N.to_nat (a-2)) ->
 emptySlots f r 3 (N.of_nat (N.to_nat (a-2))) [lvOf P (empty_row f (g 2) (pairRow u) a)] [].
Proof.
 intros Pr S0 [Y _].
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 set (wt:=[lvOf P (empty_row f (g 2) (pairRow u) a)]).
 assert (O:observed P (g 2) (readyPair P (g 0) (g 1) u) wt).
 { unfold readyPair. eapply keeping;[reflexivity|exact (proj1 S0)]. }
 assert (Hs:stocked P (dM f) wt).
 { unfold stocked,wt,empty_row. rewrite visible_row.
   change (B0of P (dM f)<=Z.of_N (a-2))%Z.
   apply large_B0;[exact HR|exact (max_width f HD)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (pk+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). rewrite N_nat_Z in Y. nia. }
 pose proof (hold_row f r 2 _ wt ltac:(lia) Pr O Hs) as P3.
 rewrite N2Nat.id.
 split;[exact P3|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ P3). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
Qed.
Theorem ten_block (v pk:nat) z (a:bool) (p y:nat) :
 RegA (Pnx P) -> 20<=pk -> pk+6<=S (Pnx P) -> payBand pk (S (Pnx P)) v ->
 emptySlots f r 3 (N.of_nat v) z [] ->
 exists w, routeActionsD P g 3 7 a p y z a p y w /\ atTen f r 3 v w.
Proof.
 intros RC L20 L6 Pay E.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Fu:forall i, i<=9 -> rowFund f r i).
 { intros i Hi. apply (lin3h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
 change (2*1+1+3) with 6 in Hh. change (2*1+1) with 3 in Hh.
 assert (FF:lin3e630_seed.fourFund f r 3).
 { split;[intros i Hi;apply Fu;lia|exact (proj1 Hh)]. }
 destruct (lin3e630_seed.payment_gate f r 3 v pk HR L20 L6 Pay FF) as [G N1].
 set (u:=sentAt f r 3 (N.of_nat v)) in *.
 destruct (action_still _ _ _ _ _ _ _ _ (lin3e572_nine.new_single P p u HR N1) eq_refl) as (Ri & _).
 destruct (odd_fourD f r 3 _ z a p y [] a p y _ HR eq_refl G E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))) as (w1 & A1 & (P7 & V7 & T7)).
 destruct (row_three f r 7 _ w1 a p (fun i Hi=>Fu i ltac:(lia)) P7 V7) as (w & A2 & P10 & T10 & V10).
 rewrite (lin3e630_odd.odd_slots f r 7 _ eq_refl) in V10.
 exists w. split.
 - exact (lin3h12_route.actions_joinD _ _ 4 3 3 _ _ _ _ _ _ _ _ _ _ _ _ A1 (proj2 (rows_still _ _ _ _ _ _ _ _ _ y A2))).
 - unfold atTen. cbv zeta. fold u.
   split;[exact P10|]. split;[rewrite V10;reflexivity|]. split;[rewrite T10;exact T7|].
   split;[exact N1|]. split.
   + unfold lin3e306_gap.short_gap,narrowSeed in *. lia.
   + intros x0 t0. exact (lin3e536_block.no_upper_merge (Pnx P) u x0 t0 RC N1).
Qed.
End Merged.
