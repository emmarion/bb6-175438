(* lin3xt0_rows (stage lin3xt0): ROWS THREE AND UP WITH ANY MIX OF TALL ROWS, by induction over the list.
   A row's kind is Old kd (the three kinds of lin3xe2_num) or Tall (lin3xt0_num.tallT: toll paid at the half marker, no marker test below it).
   Conclusion: the rows link from any front (lin3xt0_tall.linksAt), the tail is the machine's (okTail), and the RestOK shape of lin3xs4_parts (stated here in full, not imported). *)
From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test lin3xe2_num lin3xt0_tall lin3xt0_num lin3i48_shape lin3w48_c_w24_two lin3w24_tight lin3w35_second lin3e729_ready lin3e729_row lin3f57_third lin3f58_third lin3f59_rows lin3e648_initial lin3e763_facts lin3e668_law lin3e735_plain lin3e695_line lin3f61_toll lin3v18_second.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xe2_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation linksAt := lin3xt0_tall.linksAt.
Local Notation tallT := lin3xt0_num.tallT.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Inductive tkind := Old (kd:lin3xe2_num.rkind) | Tall.
Definition nextT (f:lin3f27_link.front) (U M:Z) (kd:tkind) : lin3f27_link.front := match kd with Old kd => lin3xe2_num.nextF f U M kd | Tall => frontOf (slotOf U) end.
Definition rowTT k X i (U M:Z) (kd:tkind) (e:ent) : bool := match kd with Old kd => lin3xe2_num.rowT k X i U M kd e | Tall => tallT k e U M X end.
Fixpoint upTT k X (tb:nat->ent) (i:nat) (M:Z) (us:list (Z*tkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowTT k X i U M kd (tb (S (S i))) &&& upTT k X tb (S i) ((U-9)/4) us' end.
Fixpoint upFT (f:lin3f27_link.front) (M:Z) (us:list (Z*tkind)) : list lin3f27_link.front := match us with
 | nil => nil | (U,kd)::us' => let g:=nextT f U M kd in g::upFT g ((U-9)/4) us' end.
Definition thirdTT k X (U M:Z) (kd:tkind) (e:ent) : bool := match kd with Old kd => lin3xe2_num.thirdT k X U M kd e | Tall => tallT k e U M X end.
Theorem up_rowT k X i U M kd : 7<=k -> i+6<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> Z.of_nat (md k i)=M -> rowTT k X i U M kd (direct k X (S (S i)))=true ->
 okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i) /\ Z.of_nat (ud k i)=U /\ 9<=ud k i /\
 forall fr,linkAt (12+Z.of_nat i)%Z (rowP k i) (fr,3) (nextT fr U M kd,3).
Proof.
 intros K I Kb EX EM T. destruct kd as [kd|];cbn [rowTT nextT] in T|-*.
 - destruct (lin3xe2_num.up_row k X i U M kd K I Kb EX EM T) as (O & V & N & F). split;[exact O|]. split;[exact V|]. split;[exact N|].
   intro fr. exact (lin3xt0_tall.free_link _ _ _ _ (F fr)).
 - exact (lin3xt0_num.tall_up k X i U M K I Kb EX EM T).
Qed.
Theorem third_rowT k X U M kd : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> thirdTT k X U M kd (direct k X 1)=true ->
 okThird k /\ Z.of_nat (horizonY k)=U /\ 9<=horizonY k /\ forall fr,linkAt 11 (row3 k) (fr,3) (nextT fr U M kd,3).
Proof.
 intros K EX EM T. destruct kd as [kd|];cbn [thirdTT nextT] in T|-*.
 - destruct (lin3xe2_num.third_row k X U M kd K EX EM T) as (O & V & N & F). split;[exact O|]. split;[exact V|]. split;[exact N|].
   intro fr. exact (lin3xt0_tall.free_link _ _ _ _ (F fr)).
 - exact (lin3xt0_num.tall_three k X U M K EX EM T).
Qed.
Theorem up_listT k X tb : 7<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (forall j,tb j=direct k X j) ->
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
(* THE TAIL: from the test, every row three and up links, and the tail is the machine's. *)
Theorem tail_links k z X U3 k3 us f2 : 7<=k -> z+6<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X ->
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
Lemma last_map (l:list lin3f27_link.front) (x:lin3f27_link.front) : List.last (List.map (fun h=>(h,3)) l) (x,3)=(List.last l x,3).
Proof. revert x. induction l as [|y l IH];intro x;[reflexivity|]. destruct l as [|w l];[reflexivity|]. specialize (IH x). cbn [List.map] in IH|-*. exact IH. Qed.
(* THE RestOK SHAPE of lin3xs4_parts (written out): length, growth, and a link to (F1,3). *)
Theorem tail_rest k z X U3 k3 us f2 : k=z+7 -> (Z.of_nat k<=1000000)%Z -> pK k=X ->
 thirdTT k X U3 (Z.of_nat (thirdLength (horizonX k))) k3 (direct k X 1)=true -> length us=S z -> upTT k X (direct k X) 0 ((U3-9)/4) us=true ->
 List.last (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us) f2=F1 ->
 okTail k z /\ length (tailX k z)=2+z /\ rowsGrow (tailX k z)<=rowsGrow (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) /\
 exists b,forall lo hi,dP (profile k (S z))+39<=lo -> hi+2*rowsGrow (tailX k z)+4<=limit (Pnx (Pnx (upperP k))) ->
  lin3xb7_link.linkOK 11%Z (Pnx (Pnx (upperP k))) (f2,3) (F1,b) lo hi (tailX k z).
Proof.
 intros Kz Kb EX T3 Lu Tu La. assert (K:7<=k) by lia.
 destruct (tail_links k z X U3 k3 us f2 K ltac:(lia) Kb EX T3 Lu Tu) as (O & L).
 split;[exact O|]. split;[exact (tail_len k z)|]. split;[exact (tail_grow k z K O)|]. exists 3. intros lo hi Lo Hi.
 pose proof (lin3xt0_tall.links_ok _ _ _ _ _ lo hi L) as Ok. rewrite tail_len in Ok.
 pose proof (lin3i48_shape.scale_top k z) as St. change (lin3f27_fold.liftP (3+z) (Pnx (upperP k))) with (lin3f27_fold.liftP (2+z) (Pnx (Pnx (upperP k)))) in St.
 specialize (Ok ltac:(rewrite St;exact Lo) ltac:(clear - Hi;lia)).
 change ((nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3,3)::List.map (fun g=>(g,3)) (upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us)) with (List.map (fun g=>(g,3)) (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3::upFT (nextT f2 U3 (Z.of_nat (thirdLength (horizonX k))) k3) ((U3-9)/4) us)) in Ok.
 rewrite last_map,La in Ok. exact Ok.
Qed.
