(* lin3xv6_link (stage lin3xv6, ROWS COVER): THE TAPE SIDE OF THE ROWS, from the kinds alone.
   link_of  : a row whose kind is a fact is one link, from any front; its deadline raised by one (b) when the row below it carries.  All laws are called from the shared set (lin3ya8_z_xu0_walk, lin3xs6_z_xe2_row): no cap, no width, no test.
   links_of : any stretch of rows, by induction. *)
From L3 Require lin3ya2_lean lin3e227_upper lin3e570_row lin3e584_row lin3e671_law lin3e668_law lin3xu0_row lin3xu0_walk lin3xu0_state lin3xe2_row lin3xe2_num lin3w12_rowg lin3w12_guards lin3w48_c_w12_level lin3e565_tail lin3e565_seed lin3ya8_z_xu0_state lin3ya8_z_xu0_walk lin3ya8_z_xt0_tall lin3xs6_z_xe2_row lin3xs6_z_f10_guard lin3exv_edge lin3f27_link lin3f27_fold lin3xv6_kind.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e41_tow lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3xu0_state lin3xv6_kind.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation linksAt := lin3ya8_z_xt0_tall.linksAt.
(* a paid row whose deadline was raised, marker 0 gone at the added date, and fewer than two markers to spare *)
Definition gone_tall (k j:nat) : Prop := (AP (dP (rD k j))<valueAt (rD k j) (rR k j) (rM k j) 0)%Z /\ rU k j/2<wideMarker (rD k j) (rR k j) (rU k j)+2.
(* what the cover proves of a row: its date is not small, its kind is a fact, marker 0 is saved at the last date *)
Definition Good (k j:nat) : Prop := 13<=rU k j /\ Fact k j (kindOf k j) /\ (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Lemma rok j : lin3xs6_z_f10_guard.rOK (10+Z.of_nat j) /\ lin3xs6_z_f10_guard.rOK (10+Z.of_nat j+1). Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
Lemma slot_here k j : 9<=rU k j -> lin3w48_c_w12_level.slotOf (Z.of_nat (rU k j))<=3 /\ rU k j=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength (rU k j))+lin3w48_c_w12_level.slotOf (Z.of_nat (rU k j)).
Proof. exact (lin3w48_c_w12_level.slot_at (rU k j) (Z.of_nat (rU k j)) eq_refl). Qed.
Theorem link_paid k j b f : 7<=k -> j+4<=k -> 13<=rU k j -> rU k j<rM k j -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z ->
 (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z -> (b=true -> raisedOK k j /\ ~gone_tall k j /\ f<>FV) ->
 linkAt (10+Z.of_nat j)%Z (rowV k j b Paid) (f,3) (nextS f (Z.of_nat (rU k j)) Paid,3).
Proof.
 intros K J U13 Lt Pd Z0 Rs. destruct (rok j) as (R0 & R1). destruct (slot_here k j ltac:(lia)) as (Sl & Es). unfold rowV,lim,nextS. cbv zeta. destruct b.
 - destruct (Rs eq_refl) as ([Sv|Gn] & Ng & Nf).
   + apply (lin3ya8_z_xu0_walk.tall_row k j (S (rM k j)) K J Lt ltac:(lia) Pd _ _ Sl Es _ f);[|exact R0|exact R1]. replace (S (rM k j)-1) with (rM k j) by lia. exact Sv.
   + assert (Ma:wideMarker (rD k j) (rR k j) (rU k j)+2<=rU k j/2).
     { destruct (Nat.le_gt_cases (wideMarker (rD k j) (rR k j) (rU k j)+2) (rU k j/2)) as [H|H];[exact H|]. exfalso. apply Ng. exact (conj (proj1 Gn) H). }
     exact (lin3ya8_z_xu0_walk.gone_row k j K J Lt (rM k j) _ _ _ f Lt Pd (lin3ya2_lean.row_clear k j (rU k j) K J ltac:(lia) (le_n _)) Sl Es Ma (saved_pos k j (rM k j-1) K J ltac:(lia) Z0) Gn Nf R0 R1).
 - exact (lin3ya8_z_xu0_walk.tall_row k j (rM k j) K J Lt Lt Pd _ _ Sl Es _ f Z0 R0 R1).
Qed.
Theorem link_of k j b f : 7<=k -> j+4<=k -> Good k j -> (b=true -> kindOf k j=Paid /\ raisedOK k j /\ ~gone_tall k j /\ f<>FV) ->
 linkAt (10+Z.of_nat j)%Z (rowV k j b (kindOf k j)) (f,3) (nextS f (Z.of_nat (rU k j)) (kindOf k j),3).
Proof.
 intros K J (U13 & F & Z0) Rs. destruct (rok j) as (R0 & R1).
 assert (B0:kindOf k j<>Paid -> b=false) by (intro N;destruct b;[exfalso;exact (N (proj1 (Rs eq_refl)))|reflexivity]).
 destruct (kindOf k j) eqn:Ek.
 - destruct F as (Lt & Pd). exact (link_paid k j b f K J U13 Lt Pd Z0 (fun E=>proj2 (Rs E))).
 - rewrite (B0 ltac:(discriminate)). destruct F as (Lt & Pd). exact (link_paid k j false f K J U13 Lt Pd Z0 ltac:(discriminate)).
 - rewrite (B0 ltac:(discriminate)). destruct (slot_here k j ltac:(lia)) as (Sl & Es). unfold rowV,lim,nextS. cbv zeta. cbn [Fact] in F. cbv zeta in F.
   apply lin3ya8_z_xt0_tall.free_link. pose proof (lin3ya8_z_xu0_state.tie_row k j _ f _ _ K J F Sl Es R0 R1) as G. destruct f;exact G.
 - rewrite (B0 ltac:(discriminate)). destruct F as (G & O). unfold rowV,lim,nextS. cbv zeta. rewrite <-(lin3xe2_num.odd_front _ _ (eq_refl (Z.of_nat (rU k j)))).
   apply lin3ya8_z_xt0_tall.free_link. exact (lin3xs6_z_xe2_row.low_free _ _ _ _ _ G O _ f R0 R1).
 - rewrite (B0 ltac:(discriminate)). destruct F as (O & M4 & Ch). assert (Lt:rU k j<rM k j) by (destruct O as (_ & Jm & _);lia). unfold rowV,lim,nextS. cbv zeta. apply lin3ya8_z_xt0_tall.free_link.
   exact (lin3ya8_z_xu0_walk.spent_row k j (rM k j) K J Lt O (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)) _ f M4 R0 R1).
 - rewrite (B0 ltac:(discriminate)). destruct F as (O & M4 & C5 & Ch). assert (Lt:rU k j<rM k j) by (destruct O as (_ & Jm & _);lia). unfold rowV,lim,nextS. cbv zeta. apply lin3ya8_z_xt0_tall.free_link.
   exact (lin3ya8_z_xu0_walk.bare_row k j (rM k j) K J Lt O (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)) _ f M4 C5 R0 R1).
Qed.
Definition rowsK (k j len:nat) : list (Z*rstate) := List.map (fun i=>(Z.of_nat (rU k i),kindOf k i)) (List.seq j len).
Lemma rowsK_S k j len : rowsK k j (S len)=(Z.of_nat (rU k j),kindOf k j)::rowsK k (S j) len. Proof. reflexivity. Qed.
Lemma rowsK_len k j len : length (rowsK k j len)=len. Proof. unfold rowsK. rewrite List.map_length. apply List.seq_length. Qed.
Theorem facts_K k : forall len j,(forall i,j<=i<j+len -> Good k i) -> Facts k j (rowsK k j len).
Proof.
 induction len as [|len IH];intros j G;[exact Logic.I|]. rewrite rowsK_S. cbn [Facts]. destruct (G j ltac:(lia)) as (U13 & F & _).
 split;[exact F|]. split;[reflexivity|]. split;[lia|]. apply IH. intros i I. apply G. lia.
Qed.
Theorem links_of k : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> Good k i) ->
 (forall i,j<=i -> S i<j+len -> kindOf k i=Carry -> kindOf k (S i)=Paid /\ ~gone_tall k (S i)) ->
 (b=true -> 0<len -> kindOf k j=Paid /\ raisedOK k j /\ ~gone_tall k j /\ f<>FV) ->
 linksAt (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (rowsV k j b (rowsK k j len)) (List.map (fun g=>(g,3)) (rowsFr f (rowsK k j len))).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rs;[exact Logic.I|]. rewrite rowsK_S. cbn [rowsV rowsFr List.map]. cbv zeta.
 pose proof (link_of k j b f K ltac:(lia) (G j ltac:(lia)) (fun E=>Rs E ltac:(lia))) as Lk. pose proof (rowV_size k j b (kindOf k j)) as Sz.
 cbn [lin3ya8_z_xt0_tall.linksAt]. destruct (rowV k j b (kindOf k j)) as [[[[d r] u] m] v]. split;[exact Sz|]. split;[exact Lk|].
 destruct len as [|len];[exact Logic.I|]. rewrite <-(lin3xu0_row.row_next_size k j K ltac:(lia)). replace (10+Z.of_nat j+1)%Z with (10+Z.of_nat (S j))%Z by lia.
 apply IH;[lia|intros i I;apply G;lia|intros i I1 I2;apply Ca;lia|]. intros C _.
 assert (Ec:kindOf k j=Carry) by (destruct (kindOf k j);try discriminate C;reflexivity). destruct (Ca j ltac:(lia) ltac:(lia) Ec) as (P1 & Ng).
 split;[exact P1|]. split;[|split;[exact Ng|rewrite Ec;discriminate]].
 apply (carry_raises k j K ltac:(lia)). destruct (G j ltac:(lia)) as (_ & F & _). rewrite <-Ec. exact F.
Qed.
(* THE LAST FRONT is a function of the last three rows *)
Theorem last_three k : forall len j f e,exists g,List.last (rowsFr f (rowsK k j (len+3))) e=
 nextS (nextS (nextS g (Z.of_nat (rU k (j+len))) (kindOf k (j+len))) (Z.of_nat (rU k (S (j+len)))) (kindOf k (S (j+len)))) (Z.of_nat (rU k (S (S (j+len))))) (kindOf k (S (S (j+len)))).
Proof.
 induction len as [|len IH];intros j f e.
 - exists f. rewrite Nat.add_0_r. reflexivity.
 - change (S len+3) with (S (len+3)). rewrite rowsK_S. cbn [rowsFr]. cbv zeta. replace (j+S len) with (S j+len) by lia.
   destruct (IH (S j) (nextS f (Z.of_nat (rU k j)) (kindOf k j)) e) as (g & E). exists g. rewrite <-E.
   replace (len+3) with (S (len+2)) by lia. rewrite rowsK_S. reflexivity.
Qed.
