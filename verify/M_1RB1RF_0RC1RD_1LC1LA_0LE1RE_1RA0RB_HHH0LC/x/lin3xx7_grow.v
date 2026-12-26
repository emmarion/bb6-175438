(* lin3xx7_grow (stage lin3xx7): THE DECK GROWTH WHEN ANY ROWS CARRY.  A row above a Carry row has its deadline raised by one and grows by lin3xu0_level.cost.
   lin3xu0_level.costs_low / sum_small paid for rows two, three and four only; the sizes grow by a factor four from row to row, so the sum over all raised rows is under 2 (size of the last one) + C. *)
From L3 Require lin3xx7_state lin3xv4_prod lin3xv4_state lin3ya6_lcover lin3xu0_row lin3xu0_state lin3xu0_level lin3xv6_link lin3xs4_rows lin3e671_law lin3e668_law lin3e565_tail lin3e584_row lin3e38_lvl lin3e653_start.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3ya6_lcover.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation cost := lin3xu0_level.cost.
Local Opaque lin3e671_law.rootDate lin3e653_start.horizonX lin3e653_start.horizonY lin3e584_row.profile.
Fixpoint tot k a : nat := match a with 0 => 0 | S b => tot k b+cost k b true end.
Lemma tot_mono k a b : a<=b -> tot k a<=tot k b.
Proof. induction 1 as [|b _ IH];[apply le_n|]. cbn [tot]. lia. Qed.
Local Notation xcosts := lin3xx7_state.xcosts.
Definition rowsX k (sts:nat->lin3xx7_state.xstate) (j len:nat) : list (Z*lin3xx7_state.xstate) := List.map (fun i=>(Z.of_nat (rU k i),sts i)) (List.seq j len).
Lemma rowsX_S k sts j len : rowsX k sts j (S len)=(Z.of_nat (rU k j),sts j)::rowsX k sts (S j) len. Proof. reflexivity. Qed.
Lemma rowsX_len k sts j len : length (rowsX k sts j len)=len. Proof. unfold rowsX. rewrite List.map_length,List.seq_length. reflexivity. Qed.
Theorem costs_tot k sts z : (forall i,lin3xx7_state.xCarry (sts i)=true -> i<3+z -> S i<=z) -> forall len j b,j+len<=3+z -> (b=true -> 0<len -> j<=z) ->
 xcosts k j b (rowsX k sts j len)+tot k (Nat.min j (S z))<=tot k (S z).
Proof.
 intros Up. induction len as [|len IH];intros j b L B.
 - change (tot k (Nat.min j (S z))<=tot k (S z)). apply tot_mono. lia.
 - rewrite rowsX_S. cbn [lin3xx7_state.xcosts].
   assert (Cy:lin3xx7_state.xCarry (sts j)=true -> 0<len -> S j<=z) by (intros H _;apply Up;[exact H|lia]).
   pose proof (IH (S j) (lin3xx7_state.xCarry (sts j)) ltac:(lia) Cy) as G. destruct b.
   + specialize (B eq_refl ltac:(lia)). rewrite Nat.min_l by lia. rewrite Nat.min_l in G by lia. change (tot k (S j)) with (tot k j+cost k j true) in G. lia.
   + change (cost k j false) with 0. pose proof (tot_mono k (Nat.min j (S z)) (Nat.min (S j) (S z)) ltac:(lia)). lia.
Qed.
Lemma third_le u : 2*lin3e565_tail.thirdLength u<=u.
Proof. unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (u-9) 4). lia. Qed.
Theorem tot_small k a : 7<=k -> 24<=rootDate k -> a+4<=k -> tot k (S a)+rM k a<=2*dP (rD k a)+rootDate k.
Proof.
 intros K C2. induction a as [|a IH];intro A.
 - cbn [tot]. unfold lin3xu0_level.cost. pose proof (lin3xu0_row.row_wide k 0 K A) as W.
   assert (M:rM k 0<=rootDate k/4+1) by (change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k)));unfold lin3e668_law.finalCall;pose proof (Nat.Div0.div_le_mono (rootDate k-12) (rootDate k) 4 ltac:(lia));lia).
   pose proof (Nat.Div0.mul_div_le (rootDate k) 4). lia.
 - specialize (IH ltac:(lia)). change (tot k (S (S a))) with (tot k (S a)+cost k (S a) true). unfold lin3xu0_level.cost.
   rewrite (lin3xu0_row.row_next_size k a K ltac:(lia)). change (rM k (S a)) with (lin3e565_tail.thirdLength (rU k a)).
   destruct (lin3xu0_row.date_stop k a K) as (Le & _). pose proof (third_le (rU k a)). pose proof (lin3xu0_row.row_wide k a K ltac:(lia)). unfold Pnx. lia.
Qed.
Theorem grow_all n0 z sts b : level (S n0)=z+7 -> 1<=z -> 24<=rootDate (level (S n0)) -> (forall i,lin3xx7_state.xCarry (sts i)=true -> i<3+z -> S i<=z) ->
 16*xcosts (level (S n0)) 0 b (rowsX (level (S n0)) sts 0 (3+z))<=dP (lin3e584_row.profile (level (S n0)) (S z)).
Proof.
 intros Kz Z1 C2 Up. set (k:=level (S n0)) in *. assert (K:7<=k) by lia.
 pose proof (costs_tot k sts z Up (3+z) 0 b ltac:(lia) ltac:(intros;lia)) as A. pose proof (tot_small k z K C2 ltac:(lia)) as B.
 destruct (lin3xs4_rows.scale_big n0 z Kz Z1) as (_ & TC). fold k in TC.
 assert (S4:dP (lin3e584_row.profile k (S z))=Pnx (Pnx (Pnx (dP (rD k z))))).
 { rewrite (lin3xu0_row.row_size k z K ltac:(lia)). reflexivity. }
 rewrite S4 in TC|-*. change (tot k (Nat.min 0 (S z))) with 0 in A. unfold Pnx in *. lia.
Qed.
