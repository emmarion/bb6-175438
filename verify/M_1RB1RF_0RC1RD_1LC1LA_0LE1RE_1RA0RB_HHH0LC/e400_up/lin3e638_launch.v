From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e537_cross lin3e550_first lin3e570_row lin3e572_step lin3e617_path lin3e626_clock lin3e626_kind lin3e631_shape lin3e634_seed lin3e635_stream lin3e636_base lin3e636_law lin3e636_ports lin3e637_credit lin3e637_depth lin3e637_law lin3e637_second lin3e638_origin lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path lin3e626_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e550_first lin3b2_rle lin3e631_shape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows evenReady.
From L3 Require Import lin3e635_stream lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3e636_law.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit.
Local Open Scope nat_scope.
Local Opaque earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund parent_age.
From L3 Require Import lin3e637_second.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize evenReady.
Local Opaque widthBudget payBand shifted shiftedDate.
From L3 Require Import lin3e637_law.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e637_depth lin3e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e622_guard.firstSend lin3e622_guard.newClock lin3e583_four.initialBill.
From L3 Require Import lin3e638_origin.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize parent_age shiftedDate.
Local Opaque visits readyChild shifted pairedKind pairedSize postShort clockState horizon.
Definition phaseStart n D d r :=
 shifted (clockState n D (dP d) (rowIn d r)) d r 3.
Theorem launch_child n D d r s p rho b c f m x :
 let k:=level n in let P:=dP d in let g:=rowIn d r in let u:=next_input d r 3 in
 let B:=phaseStart n D d r in let j:=parent_age 3 m in
 7<=k -> firstPrice k x -> clockAt D j<=x -> due D j ->
 1<=m -> through_age d r 3 m -> RegA P -> nextRow d f -> RegA (Pnx P) -> loneAdmission f u ->
 postShort n D d r s p rho b c ->
 visits n (S (S (length D))) (shiftedDate (visitDate D) 3) (dP f) (rowIn f u) m B /\
 exists Rt w dst,suffix (pairedKind s rho) (pairedSize P s p rho)=den Rt 0inf /\
 readyChild f u (pairedKind s rho) (pairedSize P s p rho) b w /\
 c -[tm]->+ dst /\ B Rt 1 w dst.
Proof.
 intros k P g u B j K X L Due M F G N RC Price (Size & _ & R & v & t & Tail & Pay & Empty & Start).
 pose proof (clock_visits n D P g j x K X L Due) as Law.
 split;[exact (visits_deeper n _ _ _ d r 3 f m G N ltac:(lia) eq_refl F Law)|].
 destruct Law as (Flat & _ & Mark & _).
 pose proof (proj1 Size) as St.
 pose proof (proj1 (alternate_size s p (S (Pnx P)) rho b Size)) as Ready.
 change (evenReady (nextKind s rho) (nextSize s p (S (Pnx P)) rho) (2*S (Pnx P)+2)) in Ready.
 rewrite <-(even_scale P) in Ready.
 destruct (take_marker d r 3 f _ _ t (clockState n D P g) j R c p v G (proj1 N) RC
   ltac:(unfold j,parent_age;lia) eq_refl Flat Mark (F 0 ltac:(lia)) (F 1 M) Price
   (proj1 (proj2 St)) (proj1 (proj2 (proj2 St))) Pay Empty Ready Tail Start)
   as (Rt & y & w & dst & Eq & Band & Out & Move & End).
 exists Rt,w,dst. exact (conj Eq (conj (credit_next d f u s p rho b y w (proj1 N) Size Band Out)
    (conj Move End))).
Qed.
Lemma contact_date D b j :
 length D=3 ->
 deepDate b (shiftedDate (visitDate D) 3) j+5+512=256*(4^(S b)*(j+4)).
Proof.
 intro L. rewrite deep_date. unfold shiftedDate,visitDate.
 pose proof (proj2 (family_clock D (parent_age 3 (4^b*(j+4)-4)+3))) as T.
 rewrite L in T. unfold afterDate,parent_age in *.
 change (4^4) with 256 in T. rewrite Nat.pow_succ_r',<-Nat.mul_assoc.
 pose proof (Nat.pow_nonzero 4 b ltac:(lia)). nia.
Qed.
