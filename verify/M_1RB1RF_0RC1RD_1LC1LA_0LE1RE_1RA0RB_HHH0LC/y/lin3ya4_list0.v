(* lin3ya4_list0, by hand (stage lin3ya4): A LIST OF ROWS WALKED BY THE CHILD, THE ROW ABOVE A CARRY IN ANY STATE THAT TAKES THE VISIT.
   The states are lin3xz1_state.xstate: Old s, or Any c Bd nx (carries c, runs Bd, exit front nx b f: b = the deadline is raised by one, f = the entry front).
   Walked k j b f st : the child's register walks the row, deadline raised (b) or not, from front f to cnext k j b f st (lin3xy6_walk.link; growth lin3xy6_rows.room; a raised row may use rM k j places of the limit more).
   ChildOK k j st : Walked with its own deadline from any front.   ChildUp k j st : Walked with the deadline raised by one, from any front but FV.
   cnext           : a raised old row leaves on the front it has when entered on FE (a tied one too: after its one turn the entry front is gone).
   CarryC k i sts : the row above row i takes one more visit at its deadline (lin3xz1_pass.Raises) and is walked with that deadline from whatever front row i leaves.  Nothing is asked of its date or price.
   ShortState k j : WHAT THE ROW OF GAP_short HAS TO GIVE: a state of the row with these walks; if it carries, its date is 0 mod 4 (lin3ya4_cover14 takes it as it is).
   rows_linkC     : lin3xy6_rows.rows_link for such lists; Sl is a place in the limit for the raised deadlines.   linkedC : the entry's side (lin3xz1_pass.linked: a tied row above a carry is accepted).
   No level cap, no width, no test. *)
From L3 Require lin3xz1_grow lin3xz1_pass lin3xy6_rows lin3xy6_walk lin3xw1_row lin3xv4_link lin3xu0_level lin3f27_fold lin3f27_link lin3v22_rows lin3xu0_row lin3e714_train.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xz1_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsX := lin3xz1_grow.rowsX.
Local Notation oldV := lin3xu0_level.oldV.
Local Notation link := lin3xy6_walk.link.
Local Notation room := lin3xy6_rows.room.
Definition cnext k j (b:bool) (f:lin3f27_link.front) (st:xstate) : lin3f27_link.front := match st with
 | Old Lean => lin3xv4_link.leanFront (rU k j) | Old (Reg Carry) => FE | Old (Reg _) => lin3xw1_row.kidF k j (if b then FE else f) | Any _ _ nx => nx b f end.
Fixpoint clast k (sts:nat->xstate) (j:nat) (b:bool) (len:nat) (f:lin3f27_link.front) : lin3f27_link.front := match len with 0 => f | S len' => clast k sts (S j) (xCarry (sts j)) len' (cnext k j b f (sts j)) end.
Definition Walked k j (b:bool) (f:lin3f27_link.front) (st:xstate) : Prop := forall mg lo hi,(1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4+(if b then rM k j else 0)<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (cnext k j b f st) lo hi (room k j b) (xrowB k j b st).
Definition ChildOK k j (st:xstate) : Prop := forall f,Walked k j false f st.
Definition ChildUp k j (st:xstate) : Prop := forall f,f<>lin3f27_link.FV -> Walked k j true f st.
Definition CarryC k i (sts:nat->xstate) : Prop := lin3xz1_pass.Raises k (S i) (sts (S i)) /\ forall b f,Walked k (S i) true (cnext k i b f (sts i)) (sts (S i)).
Definition ShortState k j : Prop := exists st,xFact k j st /\ ChildOK k j st /\ (raisedOK k j -> ChildUp k j st) /\ (xCarry st=true -> rU k j mod 4=0).
Definition grewC k sts j b len := rowsGrow (List.map (oldV k) (List.seq j len))+xcosts k j b (rowsX k sts j len).
Lemma grewC_S k sts j b len : grewC k sts j b (S len)=room k j b+grewC k sts (S j) (xCarry (sts j)) len.
Proof. unfold grewC,room,lin3xy6_rows.room. rewrite lin3xz1_grow.rowsX_S. cbn [List.seq List.map xcosts]. unfold lin3xu0_level.oldV at 1. cbn [lin3f27_fold.rowsGrow]. lia. Qed.
Theorem rows_linkC k sts : 7<=k -> forall Sl len j b f mg lo hi,j+len+3<=k -> (forall i,j<=i<j+len -> ChildOK k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> CarryC k i sts /\ rM k (S i)<=Sl) -> (0<len -> Walked k j b f (sts j) /\ (b=true -> rM k j<=Sl)) -> (1<=mg)%Z -> 64<=lo ->
 Z.to_nat (mg+2*Z.of_nat len-536870912)+(liftP len (dP (rD k j))+37)<=lo -> hi+grewC k sts j b len+4+Sl<=limit (dP (rD k j)) ->
 exists mg',(mg<=mg'<=mg+2*Z.of_nat len)%Z /\ link mg mg' (dP (rD k j)) (liftP len (dP (rD k j))) f (clast k sts j b len f) lo hi (grewC k sts j b len) (xrowsB k j b (rowsX k sts j len)).
Proof.
 intros K Sl. induction len as [|len IH];intros j b f mg lo hi Ln G Ca Rs M1 L64 Lo Hi.
 - exists mg. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ 0);[lia|]. exact (lin3xy6_walk.link_none mg _ f lo hi).
 - rewrite grewC_S in Hi|-*. rewrite lin3xz1_grow.rowsX_S. cbn [xrowsB clast lin3f27_fold.liftP] in *. pose proof (lin3v22_rows.le_liftP len (Pnx (dP (rD k j)))) as LL.
   destruct (Rs ltac:(lia)) as (Rw & Rl).
   destruct (Rw mg lo hi M1 L64 ltac:(lia) ltac:(destruct b;[specialize (Rl eq_refl)|];lia)) as (m1 & B1 & L1).
   destruct len as [|len].
   + exists m1. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ (room k j b));[lia|]. cbn [lin3xz1_grow.rowsX List.seq List.map xrowsB clast lin3f27_fold.liftP]. exact L1.
   + assert (Nx:0<S len -> Walked k (S j) (xCarry (sts j)) (cnext k j b f (sts j)) (sts (S j)) /\ (xCarry (sts j)=true -> rM k (S j)<=Sl)).
     { intros _. destruct (xCarry (sts j)) eqn:Ec;[|split;[exact (G (S j) ltac:(lia) _)|discriminate]]. destruct (Ca j (le_n _) ltac:(lia) Ec) as ((_ & W) & Ls). exact (conj (W b f) (fun _=>Ls)). }
     pose proof (lin3xu0_row.row_next_size k j K ltac:(lia)) as Sz. pose proof (lin3f27_link.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM.
     destruct (IH (S j) (xCarry (sts j)) (cnext k j b f (sts j)) m1 lo (hi+room k j b) ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) Nx ltac:(lia) L64 ltac:(rewrite Sz;lia) ltac:(rewrite Sz;lia)) as (m2 & B2 & L2).
     rewrite Sz in L2. exists m2. split;[lia|]. exact (lin3xy6_walk.link_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L1 L2).
Qed.
(* THE ENTRY'S SIDE *)
Lemma linkedC k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ lin3xz1_pass.Raises k (S i) (sts (S i))) -> lin3xz1_pass.linked k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [lin3xz1_pass.linked]. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 intro C. destruct (H j ltac:(lia) C) as (A & B). destruct len as [|len];[lia|]. rewrite lin3xz1_grow.rowsX_S. exact B.
Qed.
Lemma factsC k sts len : forall j,(forall i,j<=i<j+len -> xFact k i (sts i) /\ 9<=rU k i) -> xFacts k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [xFacts]. destruct (H j ltac:(lia)) as (A & B). split;[exact A|]. split;[reflexivity|]. split;[exact B|]. apply IH. intros i I. exact (H i ltac:(lia)).
Qed.
