From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_lift lin3e570_row lin3e572_step lin3e583_four lin3e626_kind lin3e628_ratio lin3e630_seed lin3e631_shape lin3e634_seed lin3e636_ports lin3e637_credit lin3i14_e626_kind lin3i14_e631_shape lin3i14_e636_ports lin3i14_e637_second lin3i14_e637_start lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3b2_rle lin3e631_shape lin3i14_e631_shape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows stableSize.
From L3 Require Import lin3e570_row lin3e570_lift lin3e630_seed lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows evenReady.
From L3 Require Import lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input lin3e635_stream.beside emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports lin3e583_four.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit.
Local Open Scope nat_scope.
Local Opaque earlyCredit initialBill fourFund lin3e635_stream.parent_age.
From L3 Require Import lin3i14_e637_start lin3i14_e637_second.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age stableSize evenReady.
Local Opaque payBand shifted shiftedDate.
Definition pairedKind s rho := evenKind (nextKind s rho).
Definition pairedSize P s p rho :=
 evenWidth (nextKind s rho) (nextSize s p (S (Pnx P)) rho) (PEof (Pnx P)).
Lemma credit_next d f r s p rho b y t :
 let P:=dP d in let C:=Pnx P in let q:=S C in let a:=nextKind s rho in let w:=nextSize s p q rho in
 dP f=C -> widthBudget s p q (S b) -> payBand w (PEof C) y ->
 emptySlots f r 1 (N.of_nat y) t [] ->
 readyChild f r (pairedKind s rho) (pairedSize P s p rho) b t.
Proof.
 intros P C q a w J Size Pay Empty.
 destruct (alternate_size s p q rho b Size) as (Ready & N & _).
 assert (U:PEof C=2*q+2) by exact (even_scale P).
 unfold readyChild. rewrite J. change (widthBudget (evenKind a) (evenWidth a w (PEof C)) (S (Pnx C)) b /\ exists y,earlyCredit C y /\ emptySlots f r 1 (N.of_nat y) t []).
 assert (Growth:S (Pnx C)=growChild q) by exact (child_growth P).
 rewrite U,Growth.
 split;[exact N|]. exists y. split;[|exact Empty].
 apply (early_return C a w y);[pose proof (proj1 (proj2 Ready));unfold w,a;lia| |exact Pay].
 rewrite U,Growth. pose proof (proj2 N). unfold w,a. lia.
Qed.
Theorem ready_step d f r n D Q A m s p b R t c :
 let P:=dP d in let C:=Pnx P in let q:=S C in let u:=next_input d r 5 in
 8<=P -> RegA P -> nextRow d f -> RegA C ->
 initialBill d r -> fourFund d r 5 -> fourFund d r 9 -> loneAdmission f u ->
 13<=m -> visits n D Q P (rowIn d r) m A ->
 readyChild d r s p (S b) t -> suffix s p=den R 0inf -> A R 1 t c ->
 exists rho Rt v y w dst, rho<4 /\
 suffix (pairedKind s rho) (pairedSize P s p rho)=den Rt 0inf /\
 payBand p q v /\ payBand (nextSize s p q rho) (PEof C) y /\
 readyChild f u (pairedKind s rho) (pairedSize P s p rho) b w /\
 c -[tm]->+ dst /\ shifted A d r 5 Rt 1 w dst.
Proof.
 intros P C q u L G N RC Bill F F1 Price M (Flat & Short & Mark & _) (Size & Slots) E Start.
 destruct (take_short d r s p t A m R c L G ltac:(lia) Flat Short Bill (proj1 Size) Slots E Start)
   as (rho & R1 & v & z & mid & Digit & Tail & Band & Empty & Run & Next).
 pose proof (proj1 (alternate_size s p q rho b Size)) as Ready.
 assert (U:PEof C=2*q+2) by exact (even_scale P).
 change (evenReady (nextKind s rho) (nextSize s p q rho) (2*q+2)) in Ready. rewrite <-U in Ready.
 destruct (take_marker d r 5 f _ _ z A m R1 mid p v G (proj1 N) RC M eq_refl
    Flat Mark F F1 Price (proj1 (proj2 (proj1 Size))) (proj1 (proj2 (proj2 (proj1 Size))))
    Band Empty Ready Tail Next) as (Rt & y & w & dst & Eq & Pay & Out & Move & End).
 exists rho,Rt,v,y,w,dst. exact (conj Digit (conj Eq (conj Band (conj Pay
   (conj (credit_next d f u s p rho b y w (proj1 N) Size Pay Out)
   (conj (progress_trans _ _ _ _ Run Move) End)))))).
Qed.
