(* lin3ya8_z_xt0_rows: lin3xt0_rows over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e573_order lin3e714_train lin3e729_caller lin3e93_sweep lin3xs6_z_xb7_link.
From L3 Require lin3e584_plan lin3e584_row lin3e653_find lin3e768_choose lin3e671_law lin3f27_fold lin3i48_shape lin3i49_rows lin3w01_ties lin3w12_rowg lin3xe2_num lin3ya3_z_xe2_num lin3ya8_z_xt0_tall lin3ya8_z_xt0_num lin3i48_shape.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_rows lin3xs6_z_xe2_rows.
Import ListNotations.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt0_rows.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation linksAt := lin3ya8_z_xt0_tall.linksAt.
Local Notation tallT := lin3ya8_z_xt0_num.tallT.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Definition rowTT k X i (U M:Z) (kd:tkind) (e:ent) : bool := match kd with Old kd => lin3ya3_z_xe2_num.rowT k X i U M kd e | Tall => tallT k e U M X end.
Fixpoint upTT k X (tb:nat->ent) (i:nat) (M:Z) (us:list (Z*tkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowTT k X i U M kd (tb (S (S i))) &&& upTT k X tb (S i) ((U-9)/4) us' end.
Definition thirdTT k X (U M:Z) (kd:tkind) (e:ent) : bool := match kd with Old kd => lin3ya3_z_xe2_num.thirdT k X U M kd e | Tall => tallT k e U M X end.
Theorem up_rowT k X i U M kd : 7<=k -> i+6<=k -> (Z.of_nat k<=Z.of_nat k)%Z -> pK k=X -> Z.of_nat (md k i)=M -> rowTT k X i U M kd (direct k X (S (S i)))=true ->
 okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i) /\ Z.of_nat (ud k i)=U /\ 9<=ud k i /\
 forall fr,linkAt (12+Z.of_nat i)%Z (rowP k i) (fr,3) (nextT fr U M kd,3).
Proof.
 intros K I Kb EX EM T. destruct kd as [kd|];cbn [rowTT nextT] in T|-*.
 - destruct (lin3ya3_z_xe2_num.up_row k X i U M kd K I Kb EX EM T) as (O & V & N & F). split;[exact O|]. split;[exact V|]. split;[exact N|].
   intro fr. exact (lin3ya8_z_xt0_tall.free_link _ _ _ _ (F fr)).
 - exact (lin3ya8_z_xt0_num.tall_up k X i U M K I Kb EX EM T).
Qed.
Theorem third_rowT k X U M kd : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> thirdTT k X U M kd (direct k X 1)=true ->
 okThird k /\ Z.of_nat (horizonY k)=U /\ 9<=horizonY k /\ forall fr,linkAt 11 (row3 k) (fr,3) (nextT fr U M kd,3).
Proof.
 intros K EX EM T. destruct kd as [kd|];cbn [thirdTT nextT] in T|-*.
 - destruct (lin3ya3_z_xe2_num.third_row k X U M kd K EX EM T) as (O & V & N & F). split;[exact O|]. split;[exact V|]. split;[exact N|].
   intro fr. exact (lin3ya8_z_xt0_tall.free_link _ _ _ _ (F fr)).
 - exact (lin3ya8_z_xt0_num.tall_three k X U M K EX EM T).
Qed.
Theorem up_listT k X tb : 7<=k -> (Z.of_nat k<=Z.of_nat k)%Z -> pK k=X -> (forall j,tb j=direct k X j) ->
 forall us i M f,i+length us+5<=k -> Z.of_nat (md k i)=M -> upTT k X tb i M us=true ->
 (forall a,i<=a<i+length us -> okRow (profile k a) (amount k a) (ud k a) (md k a) (3+a)) /\
 linksAt (12+Z.of_nat i) (dP (profile k i)) (f,3) (List.map (rowP k) (List.seq i (length us))) (List.map (fun g=>(g,3)) (upFT f M us)).
Proof.
 intros K Kb EX Tb. induction us as [|[U kd] us IH];intros i M f I EM T.
 - split;[intros a A;cbn [length] in A;lia|exact Logic.I].
 - cbn [upTT length] in T,I. apply lin3xe2_num.both in T. destruct T as (T & Tr). rewrite Tb in T.
   destruct (up_rowT k X i U M kd K ltac:(lia) Kb EX EM T) as (O & V & N & F).
   assert (EM':Z.of_nat (md k (S i))=((U-9)/4)%Z) by (rewrite md_next;exact (length_at _ _ V N)).
   destruct (IH (S i) _ (nextT f U M kd) ltac:(lia) EM' Tr) as (A & B). split.
   + intros a Ha. cbn [length] in Ha. destruct (Nat.eq_dec a i) as [->|Ne];[exact O|exact (A a ltac:(lia))].
   + cbn [length List.seq List.map upFT]. cbv zeta. cbn [linksAt]. unfold rowP at 1. unfold rowX.
     split;[destruct (isLow (profile k i) (amount k i) (ud k i) (md k i));reflexivity|]. split;[exact (F f)|].
     rewrite lin3w01_ties.scale_next in B. replace (12+Z.of_nat i+1)%Z with (12+Z.of_nat (S i))%Z by lia. exact B.
Qed.
Theorem tail_links k z X U3 k3 us f2 : 7<=k -> z+6<=k -> (Z.of_nat k<=Z.of_nat k)%Z -> pK k=X ->
 thirdTT k X U3 (Z.of_nat (thirdLength (horizonX k))) k3 (direct k X 1)=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 okTail k z /\ linksAt 11 (Pnx (Pnx (upperP k))) (f2,3) (tailX k z) ((nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3,3)::List.map (fun g=>(g,3)) (upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us)).
Proof.
 intros K Z6 Kb EX T3 Lu Tu. destruct (third_rowT k X U3 _ k3 K EX eq_refl T3) as (O3 & V3 & N3 & F3).
 assert (E4:Z.of_nat (md k 0)=((U3-9)/4)%Z) by (exact (length_at _ _ V3 N3)).
 destruct (up_listT k X _ K Kb EX (fun _=>eq_refl) us 0 _ (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ltac:(lia) E4 Tu) as (A & B). rewrite Lu in A,B.
 split;[split;[exact O3|intros a Ha;exact (A a ltac:(lia))]|].
 unfold tailX. cbn [linksAt]. change (Pnx (Pnx (upperP k))) with (dP (d4K k 0 0 0)).
 split;[unfold row3;destruct (lin3e768_choose.extra k);[reflexivity|unfold rowX;destruct (isLow _ _ _ _);reflexivity]|]. split;[exact (F3 f2)|].
 assert (E3:Pnx (dP (d4K k 0 0 0))=dP (profile k 0)) by (rewrite (lin3i49_rows.dp4 k (k-7) ltac:(lia));reflexivity).
 rewrite E3. change (11+1)%Z with 12%Z. exact B.
Qed.
Theorem tail_rest k z X U3 k3 us f2 : k=z+7 -> (Z.of_nat k<=Z.of_nat k)%Z -> pK k=X ->
 thirdTT k X U3 (Z.of_nat (thirdLength (horizonX k))) k3 (direct k X 1)=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 List.last (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us) f2=F1 ->
 okTail k z /\ length (tailX k z)=2+z /\ rowsGrow (tailX k z)<=rowsGrow (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) /\
 exists b,forall lo hi,Z.to_nat (13+Z.of_nat z-536870912)+(dP (profile k (S z))+39)<=lo -> hi+2*rowsGrow (tailX k z)+4<=limit (Pnx (Pnx (upperP k))) ->
  lin3xs6_z_xb7_link.linkOK 11%Z (Pnx (Pnx (upperP k))) (f2,3) (F1,b) lo hi (tailX k z).
Proof.
 intros Kz Kb EX T3 Lu Tu La. assert (K:7<=k) by lia.
 destruct (tail_links k z X U3 k3 us f2 K ltac:(lia) Kb EX T3 Lu Tu) as (O & L).
 split;[exact O|]. split;[exact (tail_len k z)|]. split;[exact (tail_grow k z K O)|]. exists 3. intros lo hi Lo Hi.
 pose proof (lin3ya8_z_xt0_tall.links_ok _ _ _ _ _ lo hi L) as Ok. rewrite tail_len in Ok.
 pose proof (lin3i48_shape.scale_top k z) as St. change (lin3f27_fold.liftP (3+z) (Pnx (upperP k))) with (lin3f27_fold.liftP (2+z) (Pnx (Pnx (upperP k)))) in St.
 specialize (Ok ltac:(rewrite St;clear -Lo;lia) ltac:(clear - Hi;lia)).
 change ((nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3,3)::List.map (fun g=>(g,3)) (upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us)) with (List.map (fun g=>(g,3)) (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us)) in Ok.
 rewrite last_map,La in Ok. exact Ok.
Qed.
End WidthS.
