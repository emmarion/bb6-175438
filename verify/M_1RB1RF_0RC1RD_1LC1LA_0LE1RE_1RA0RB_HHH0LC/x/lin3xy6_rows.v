(* lin3xy6_rows, by hand (stage lin3xy6): A LIST OF ROWS WALKED BY THE CHILD, EACH ROW IN ITS OWN STATE.
   GoodK    : lin3xx7_cover.GoodX (an old state, a leaning row, or a law) with the child's reading of the law's slot (lin3xy6_law.slot0) at every margin.
   low_state: the spent row at a high price has such a state.
   row_link : one row in any state is a link (lin3xy6_walk.link) from any front; after a Carry row the row is Paid with its deadline raised, from front FE.
   rows_link: the list; its growth is that of the old rows and the costs of the extra turns.   last_front : the three top rows bring every front to F1.
   No level cap, no width, no test. *)
From L3 Require lin3xy0_row lin3xy6_walk lin3xx7_cover lin3xx7_state lin3xx7_grow lin3xx7_law lin3xw1_rows lin3ya4_car1 lin3xu0_level lin3f27_fold lin3v22_rows lin3xw3_low.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xv4_state lin3ya6_lcover lin3xx7_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation GoodX := lin3xx7_cover.GoodX.
Local Notation rowsX := lin3xx7_grow.rowsX.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation oldV := lin3xu0_level.oldV.
Local Notation cost := lin3xu0_level.cost.
Local Notation link := lin3xy6_walk.link.
Local Notation slot0 := lin3xy6_law.slot0.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition childRead k j (Sl:list lin3b2_rle.run->list lin3b2_rle.run) f : Prop := forall mg,rOK mg -> rOK (mg+1) -> exists gr,gr<=4*dP (rD k j)+13 /\ slot0 gr (4*dP (rD k j)+13) (dP (rD k j)) mg f Sl.
Definition GoodK k j (st:xstate) : Prop := GoodX k j st /\ match st with Law Sl f => lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j) /\ childRead k j Sl f | _ => True end.
Lemma good_old k j : GoodE k j -> GoodK k j (Old (kindE k j)).
Proof. intro G. split;[|exact Logic.I]. split;[exact (proj1 G)|exact (conj eq_refl G)]. Qed.
Theorem even_row k j : 7<=k -> j+4<=k -> 13<=rU k j -> S (rU k j)<rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> rU k j mod 2=0 -> (price k j<=AP (dP (rD k j)))%Z ->
 lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j).
Proof.
 intros K J U13 Jm Last Ev Cap.
 destruct (next_paid k j _ _ (rU k j) K (lin3xu0_row.row_is k j K J) ltac:(lia) (past_ceiling k j K J ltac:(lia))) as (Pd & Ma).
 assert (T:(price k j<rowToll k j)%Z) by (exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J))).
 exact (conj Ev (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) U13) (conj Cap (conj T (conj Pd (conj Ma Last))))))).
Qed.
Theorem low_state k j : 7<=k -> j+4<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) -> 13<=rU k j -> S (rU k j)<rM k j -> rU k j mod 2=0 -> (price k j<=AP (dP (rD k j)))%Z ->
 (352*4^Z.of_nat (dP (rD k j))<15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))%Z -> lin3xx7_law.lowRoom k j -> exists st,GoodK k j st /\ xCarry st=false.
Proof.
 intros K J Cb H U13 Jm Ev Cap Hi Rm. pose proof (zero_low k j K J Cb H) as Z0. pose proof (saved_pos k j (rM k j-1) K J ltac:(lia) Z0) as Last.
 destruct (lin3xy6_law.low_law k j K J U13 Jm Last Ev Cap Hi Rm) as (Sl & Lf & Rd). exists (Law Sl (lin3xw4_link.deepFront (rU k j))). split;[|reflexivity].
 split;[|exact (conj (even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. pose proof (Nat.div_mod_eq (rU k j) 4). pose proof (Nat.div_mod_eq (rU k j) 2). lia.
Qed.
Definition knext k j (f:lin3f27_link.front) (st:xstate) : lin3f27_link.front := match st with
 | Old Lean => lin3xv4_link.leanFront (rU k j) | Old (Reg Carry) => FE | Old (Reg _) => kidF k j f | Law _ g => g end.
Fixpoint klast k (sts:nat->xstate) (j len:nat) (f:lin3f27_link.front) : lin3f27_link.front := match len with 0 => f | S len' => klast k sts (S j) len' (knext k j f (sts j)) end.
Definition room k j b := rowGrow (rD k j) (rR k j) (rU k j) (rM k j)+cost k j b.
Definition Raised k j b f st : Prop := b=true -> st=Old (Reg Paid) /\ f=FE /\ raisedOK k j.
Theorem row_link k j b st mg f lo hi : 7<=k -> j+4<=k -> GoodK k j st -> Raised k j b f st -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (knext k j f st) lo hi (room k j b) (xrowB k j b st).
Proof.
 intros K J (G & Rd) Rs M1 L64 Lo Hi. assert (R0:rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 assert (Lo':Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo) by lia. unfold room in *.
 destruct b.
 - destruct (Rs eq_refl) as (-> & -> & Rz). destruct G as (_ & E & (U13 & Gg & _ & _)). assert (Ne:~leans k j) by (intro L;rewrite (kindE_lean k j L) in E;discriminate E). rewrite (kindE_reg k j Ne) in E. injection E as E.
   pose proof (lin3ya4_car1.raised_link k j K J (Gg Ne) (eq_sym E) Rz mg lo hi M1 L64 Lo ltac:(unfold lin3xu0_level.cost in Hi;lia)) as L1.
   pose proof (lin3xu0_level.rowV_grow k j true Paid K) as Gr. pose proof (Gg Ne) as (_ & Fk & _). rewrite <-E in Fk. specialize (Gr Fk). cbn [lin3xu0_level.oldV] in Gr.
   pose proof (lin3v22_rows.mg_range [rowV k j true Paid] mg) as Mr. apply lin3xy6_walk.link_rows in L1. unfold rowV in *. cbv zeta in *.
   eexists. split;[|exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold lin3xu0_level.oldV in Gr;rewrite (lin3xu0_level.grow_one (rD k j) (rR k j) (rU k j) (rM k j)) in Gr;exact Gr) L1)].
   cbn [lin3f27_fold.rowsMg]. match goal with |- context[lin3f27_link.botMg ?v] => pose proof (lin3f27_fold.botMg_bound v) end. lia.
 - clear Rs. cbn [lin3xu0_level.cost] in *. unfold lin3xu0_level.cost in *. rewrite Nat.add_0_r in *. destruct st as [s|Sl f0].
   2:{ destruct G as (_ & Lf & _). destruct Rd as (Er & Rd). destruct (Rd mg R0 R1) as (gr & Gr & Sr). exists (mg+1)%Z. split;[lia|]. exact (lin3xy6_walk.law_link k j K J Sl f0 gr mg f lo hi Er Gr Sr R0 ltac:(unfold Pnx in Lo';lia) (Nat.le_trans _ _ _ Lo' (Nat.le_add_r _ _)) Hi). }
   destruct G as (_ & E & (U13 & Gg & Fe & _)). destruct (leans_dec k j) as [L|L].
   + rewrite (kindE_lean k j L) in E,Fe. subst s. exists (mg+1)%Z. split;[lia|]. exact (lin3xy6_walk.lean_link k j K J mg f lo hi Fe R0 R1 Lo' Hi).
   + rewrite (kindE_reg k j L) in E. subst s. pose proof (Gg L) as Gd. pose proof Gd as (_ & Fk & _).
     pose proof (lin3xu0_level.rowV_grow k j false (kindOf k j) K Fk) as Gr. unfold lin3xu0_level.oldV,lin3xu0_level.cost in Gr. rewrite lin3xu0_level.grow_one,Nat.add_0_r in Gr.
     destruct (kind_dec (kindOf k j) Carry) as [C|C].
     * exists (mg+1)%Z. split;[lia|]. rewrite C in *. cbn [knext xrowB erowB]. exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ Gr (lin3xy6_walk.carry_link k j K J mg f lo hi Fk R0 Lo' ltac:(lia))).
     * pose proof (lin3xw1_row.kid_link k j mg f lo hi K J Gd C M1 L64 Lo ltac:(unfold lin3xw1_row.kidV;lia)) as L1. apply lin3xy6_walk.link_rows in L1.
       pose proof (lin3v22_rows.mg_range [lin3xw1_row.kidV k j] mg) as Mr.
       exists (lin3f27_fold.rowsMg mg [lin3xw1_row.kidV k j]). split.
       { destruct (lin3xw1_row.kidV k j) as [[[[a1 a2] a3] a4] v]. cbn [lin3f27_fold.rowsMg]. pose proof (lin3f27_fold.botMg_bound v). lia. }
       assert (Kn:knext k j f (Old (Reg (kindOf k j)))=kidF k j f) by (cbn [knext];destruct (kindOf k j);try reflexivity;exfalso;exact (C eq_refl)). rewrite Kn.
       assert (Sz:lin3f27_fold.liftP (length [lin3xw1_row.kidV k j]) (dP (rD k j))=Pnx (dP (rD k j))) by reflexivity. rewrite Sz in L1.
       exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ Gr L1).
Qed.
Definition grew k sts j b len := rowsGrow (List.map (oldV k) (List.seq j len))+xcosts k j b (rowsX k sts j len).
Lemma grew_S k sts j b len : grew k sts j b (S len)=room k j b+grew k sts (S j) (xCarry (sts j)) len.
Proof. unfold grew,room. rewrite lin3xx7_grow.rowsX_S. cbn [List.seq List.map xcosts]. unfold lin3xu0_level.oldV at 1. cbn [lin3f27_fold.rowsGrow]. lia. Qed.
Theorem rows_link k sts : 7<=k -> forall len j b f mg lo hi,j+len+3<=k -> (forall i,j<=i<j+len -> GoodK k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> sts (S i)=Old (Reg Paid)) -> (0<len -> Raised k j b f (sts j)) -> (1<=mg)%Z -> 64<=lo ->
 Z.to_nat (mg+2*Z.of_nat len-536870912)+(liftP len (dP (rD k j))+37)<=lo -> hi+grew k sts j b len+4<=limit (dP (rD k j)) ->
 exists mg',(mg<=mg'<=mg+2*Z.of_nat len)%Z /\ link mg mg' (dP (rD k j)) (liftP len (dP (rD k j))) f (klast k sts j len f) lo hi (grew k sts j b len) (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f mg lo hi Ln G Ca Rs M1 L64 Lo Hi.
 - exists mg. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ 0);[lia|]. exact (lin3xy6_walk.link_none mg _ f lo hi).
 - rewrite grew_S in Hi|-*. rewrite lin3xx7_grow.rowsX_S. cbn [xrowsB klast lin3f27_fold.liftP] in *. pose proof (lin3v22_rows.le_liftP len (Pnx (dP (rD k j)))) as LL.
   destruct (row_link k j b (sts j) mg f lo hi K ltac:(lia) (G j ltac:(lia)) (Rs ltac:(lia)) M1 L64 ltac:(lia) ltac:(lia)) as (m1 & B1 & L1).
   assert (Nx:0<len -> Raised k (S j) (xCarry (sts j)) (knext k j f (sts j)) (sts (S j))).
   { intros Le Ec. pose proof (Ca j (le_n _) ltac:(lia) Ec) as P1. pose proof (carry_is _ Ec) as E. split;[exact P1|]. split;[rewrite E;reflexivity|].
     pose proof (lin3xx7_cover.factX k j _ (proj1 (G j ltac:(lia)))) as Fj. rewrite E in Fj. exact (carry_raises k j K ltac:(lia) Fj). }
   destruct len as [|len].
   + exists m1. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ (room k j b));[lia|]. cbn [lin3xx7_grow.rowsX List.seq List.map xrowsB klast lin3f27_fold.liftP]. exact L1.
   + pose proof (lin3xu0_row.row_next_size k j K ltac:(lia)) as Sz. pose proof (lin3f27_link.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM.
     destruct (IH (S j) (xCarry (sts j)) (knext k j f (sts j)) m1 lo (hi+room k j b) ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) Nx ltac:(lia) L64 ltac:(rewrite Sz;lia) ltac:(rewrite Sz;lia)) as (m2 & B2 & L2).
     rewrite Sz in L2. exists m2. split;[lia|]. exact (lin3xy6_walk.link_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L1 L2).
Qed.
Lemma klast_app k sts : forall a j b f,klast k sts j (a+b) f=klast k sts (j+a) b (klast k sts j a f).
Proof. induction a as [|a IH];intros j b f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add klast]. rewrite IH. replace (S j+a) with (j+S a) by lia. reflexivity. Qed.
(* THE LAST FRONT: the argument of lin3xw1_rows.kid_top with states *)
Theorem last_front k sts z j f : k=z+7 -> j<=z -> (forall i,z<=i<3+z -> GoodK k i (sts i)) -> topDates k -> klast k sts j (3+z-j) f=F1.
Proof.
 intros Kz Jz G (D0 & D1 & D2 & D3 & D4). assert (K:7<=k) by lia. replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 replace (3+z-j) with ((z-j)+3) by lia. rewrite klast_app. replace (j+(z-j)) with z by lia. set (g:=klast k sts j (z-j) f). cbn [klast].
 destruct (G z ltac:(lia)) as (Ga & _). destruct (G (S z) ltac:(lia)) as (Gb & Rb). destruct (G (S (S z)) ltac:(lia)) as (Gc & _).
 assert (Oz:sts z=Old (kindE k z)).
 { destruct (sts z) as [s|Sl g0];destruct Ga as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _ & Q2 & _). destruct D3 as [E3|E3];[lia|]. destruct E3 as (_ & E3). change (price k z<rowToll k z)%Z in Q2. lia. }
 assert (Ox:sts (S (S z))=Old (kindE k (S (S z)))).
 { destruct (sts (S (S z))) as [s|Sl g0];destruct Gc as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _). lia. }
 rewrite Oz,Ox in *. destruct Ga as (Ua & _ & Ga). destruct Gc as (Uc & _ & Gc).
 assert (Fk:forall i,GoodE k i -> forall s,kindE k i=Reg s -> s=kindOf k i /\ Fact k i s).
 { intros i (_ & Gg & _) s E. destruct (leans_dec k i) as [L|L];[rewrite (kindE_lean k i L) in E;discriminate E|]. rewrite (kindE_reg k i L) in E. injection E as <-. split;[reflexivity|exact (proj1 (proj2 (Gg L)))]. }
 assert (Ka:kindE k z=Reg Tie \/ kindE k z=Reg Paid) by (destruct D3 as [E|E];[left;exact (tie_reg k z E)|right;exact (paid_reg k z K ltac:(lia) E)]).
 assert (A:knext k z g (Old (kindE k z))<>F1).
 { assert (Q:kidF k z g<>F1).
   { destruct Ka as [Ka|Ka];destruct (Fk z Ga _ Ka) as (E & F);rewrite E in F;rewrite (lin3xw1_rows.kidF_old k z g ltac:(lia) ltac:(rewrite <-E;tauto) F),(lin3xw1_rows.slot_two (rU k z) 2 ltac:(lia) D0);
      destruct (match kindOf k z with Tie => _ | _ => false end);discriminate. }
   destruct Ka as [Ka|Ka];rewrite Ka;exact Q. }
 assert (B:forall h,h<>F1 -> knext k (S z) h (sts (S z))=F1).
 { intros h Nh. destruct (sts (S z)) as [s|Sl g0];[|exact (proj2 (proj2 Gb) D1)]. destruct Gb as (Ub & Es & Gb). destruct s as [s|];[|cbn [knext];unfold lin3xv4_link.leanFront;rewrite D1;reflexivity].
   destruct (Fk (S z) Gb s (eq_sym Es)) as (E & F). destruct (kind_dec s Carry) as [C|C].
   { exfalso. rewrite C in F. destruct F as (_ & M4 & _). lia. }
   assert (Kn:knext k (S z) h (Old (Reg s))=kidF k (S z) h) by (cbn [knext];destruct s;try reflexivity;exfalso;exact (C eq_refl)). rewrite Kn. rewrite E in F,C. clear Es Kn E s.
   destruct (kindOf k (S z)) eqn:Ek.
   1,2,3:rewrite (lin3xw1_rows.kidF_old k (S z) _ ltac:(lia) ltac:(rewrite Ek;tauto) ltac:(rewrite Ek;exact F)),(lin3xw1_rows.slot_two (rU k (S z)) 3 ltac:(lia) D1),Ek.
   1,2:reflexivity.
   - destruct h;[reflexivity|exfalso;exact (Nh eq_refl)|reflexivity].
   - unfold lin3xw1_row.kidF. rewrite Ek,D1. reflexivity.
   - unfold lin3xw1_row.kidF. rewrite Ek. reflexivity.
   - exfalso. exact (C eq_refl). }
 rewrite (B _ A),(tie_reg k (S (S z)) D4). destruct (Fk _ Gc _ (tie_reg k (S (S z)) D4)) as (E & F). rewrite E in F. cbn [knext].
 rewrite (lin3xw1_rows.kidF_old k (S (S z)) F1 ltac:(lia) ltac:(rewrite <-E;tauto) F),(lin3xw1_rows.slot_two (rU k (S (S z))) 1 ltac:(lia) D2),<-E. reflexivity.
Qed.
