(* lin3yb8_row, by hand (stage lin3yb8): A CARRYING ROW OF THE CHILD AT EVERY PRICE WITH 15 A <= 352 TOPS, ANY ROW INDEX, AS A STATE OF THE ROWS WALK.
   GoodW k j st : lin3xy6_rows.GoodK, or the row is lin3xy4_gate.wideRow and st is the old carrying state Old (Reg Carry).  The tape is the one of Carry; only its Fact (which stops at 5.5 tops) is not asked.
   wide_link  : the crossing: the child's register walks such a row from any front to front FE (slot: lin3ya4_wide0.slot_wide, walk: lin3xy6_walk.law_link).
   row_linkW, rows_linkW : lin3xy6_rows.row_link, rows_link for GoodW (rows_linkW is its text).
   pass_W     : the entry passes rows three and up in such states: lin3xy4_pass.pass_all, the states read as lin3xy4_state.Any (any_law, any_wide).
   The row above a carry is asked to be Paid, as in the old theorems (GAP_next is not touched).   No level cap, no width, no test; no level, no step bound. *)
From L3 Require lin3xy6_rows lin3xy6_law lin3xy4_gate lin3xy4_rows lin3xy4_state lin3xy4_pass lin3ya4_wide0 lin3xv4_entry.
From L3 Require lin3xy0_row lin3xy6_walk lin3xx7_cover lin3xx7_state lin3xx7_grow lin3xx7_law lin3xw1_rows lin3ya4_car1 lin3xu0_level lin3f27_fold lin3v22_rows lin3xw3_low.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xv4_state lin3ya6_lcover lin3xx7_state.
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
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation knext := lin3xy6_rows.knext.
Local Notation klast := lin3xy6_rows.klast.
Local Notation room := lin3xy6_rows.room.
Local Notation grew := lin3xy6_rows.grew.
Local Notation grew_S := lin3xy6_rows.grew_S.
Local Notation Raised := lin3xy6_rows.Raised.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition GoodW k j (st:xstate) : Prop := GoodK k j st \/ (wideRow k j /\ st=Old (Reg Carry)).
(* every carrying state is such a row, the old one too *)
Theorem carry_wide k j st : GoodW k j st -> xCarry st=true -> wideRow k j.
Proof.
 intros [(G & _)|(W & _)] E;[|exact W]. pose proof (lin3xx7_cover.factX k j _ G) as F. rewrite (carry_is _ E) in F. destruct F as (Ev & M4 & _ & Ch). exact (conj Ev (conj M4 Ch)).
Qed.
Lemma good_calm k j st : GoodW k j st -> xCarry st=false -> GoodK k j st.
Proof. intros [G|(_ & E)] C;[exact G|rewrite E in C;discriminate C]. Qed.
Lemma link_ext mg mg' P P' fr fo lo hi g B B' : (forall T,B T=B' T) -> link mg mg' P P' fr fo lo hi g B -> link mg mg' P P' fr fo lo hi g B'.
Proof. intros E A q s Q H. destruct (A q s Q H) as (o & l & e & q1 & R1 & M1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact M1|]. split;[exact W1|]. intro T. rewrite <-E. exact (D1 T). Qed.
Theorem wide_link k j mg f lo hi : 7<=k -> j+4<=k -> wideRow k j -> rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+rowGrow (rD k j) (rR k j) (rU k j) (rM k j)+4<=limit (dP (rD k j)) ->
 link mg (mg+1) (dP (rD k j)) (Pnx (dP (rD k j))) f FE lo hi (rowGrow (rD k j) (rR k j) (rU k j) (rM k j)) (lin3f27_fold.rowsRuns [rowV k j false Carry]).
Proof.
 intros K J W R0 L64 Lo Hi.
 assert (Sl:slot0 1 (4*dP (rD k j)+13) (dP (rD k j)) mg FE (lin3e729_slots.slotRuns (dP (rD k j)) (lin3xu0_walk.bareSlot k j))).
 { intros y s Y Lim H. exact (lin3ya4_wide0.slot_wide k j K J W mg R0 y s Y ltac:(lia) H). }
 refine (link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (lin3ya4_wide0.law_carry k j W false T)) _).
 exact (lin3xy6_walk.law_link k j K J _ FE 1 mg f lo hi (proj1 W) ltac:(lia) Sl R0 L64 (Nat.le_trans _ _ _ Lo (Nat.le_add_r _ _)) Hi).
Qed.
Section Walk.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Theorem row_linkW j b st mg f lo hi : 7<=k -> j+4<=k -> GoodW k j st -> Raised k j b f st -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (knext k j f st) lo hi (room k j b) (xrowB k j b st).
Proof.
 intros K J [G|(W & ->)] Rs M1 L64 Lo Hi;[exact (lin3xy6_rows.row_link k j b st mg f lo hi K J G Rs M1 L64 Lo Hi)|].
 destruct b;[destruct (Rs eq_refl) as (E & _);discriminate E|]. unfold lin3xy6_rows.room,lin3xu0_level.cost in *. rewrite Nat.add_0_r in *.
 exists (mg+1)%Z. split;[lia|]. exact (wide_link k j mg f lo hi K J W ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L64 ltac:(lia) Hi).
Qed.
Theorem rows_linkW sts : 7<=k -> forall len j b f mg lo hi,j+len+3<=k -> (forall i,j<=i<j+len -> GoodW k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> sts (S i)=Old (Reg Paid)) -> (0<len -> Raised k j b f (sts j)) -> (1<=mg)%Z -> 64<=lo ->
 Z.to_nat (mg+2*Z.of_nat len-536870912)+(liftP len (dP (rD k j))+37)<=lo -> hi+grew k sts j b len+4<=limit (dP (rD k j)) ->
 exists mg',(mg<=mg'<=mg+2*Z.of_nat len)%Z /\ link mg mg' (dP (rD k j)) (liftP len (dP (rD k j))) f (klast k sts j len f) lo hi (grew k sts j b len) (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f mg lo hi Ln G Ca Rs M1 L64 Lo Hi.
 - exists mg. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ 0);[lia|]. exact (lin3xy6_walk.link_none mg _ f lo hi).
 - rewrite grew_S in Hi|-*. rewrite lin3xx7_grow.rowsX_S. cbn [xrowsB klast lin3f27_fold.liftP] in *. pose proof (lin3v22_rows.le_liftP len (Pnx (dP (rD k j)))) as LL.
   destruct (row_linkW j b (sts j) mg f lo hi K ltac:(lia) (G j ltac:(lia)) (Rs ltac:(lia)) M1 L64 ltac:(lia) ltac:(lia)) as (m1 & B1 & L1).
   assert (Nx:0<len -> Raised k (S j) (xCarry (sts j)) (knext k j f (sts j)) (sts (S j))).
   { intros Le Ec. pose proof (Ca j (le_n _) ltac:(lia) Ec) as P1. pose proof (carry_is _ Ec) as E. split;[exact P1|]. split;[rewrite E;reflexivity|].
     exact (lin3xy4_rows.wide_raises n0 j K ltac:(lia) (carry_wide k j _ (G j ltac:(lia)) Ec) ltac:(lia)). }
   destruct len as [|len].
   + exists m1. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ (room k j b));[lia|]. cbn [lin3xx7_grow.rowsX List.seq List.map xrowsB klast lin3f27_fold.liftP]. exact L1.
   + pose proof (lin3xu0_row.row_next_size k j K ltac:(lia)) as Sz. pose proof (lin3f27_link.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM.
     destruct (IH (S j) (xCarry (sts j)) (knext k j f (sts j)) m1 lo (hi+room k j b) ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) Nx ltac:(lia) L64 ltac:(rewrite Sz;lia) ltac:(rewrite Sz;lia)) as (m2 & B2 & L2).
     rewrite Sz in L2. exists m2. split;[lia|]. exact (lin3xy6_walk.link_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L1 L2).
Qed.
(* THE ENTRY *)
Definition conv i (st:xstate) : lin3xy4_state.xstate := match st with
 | Old (Reg Carry) => lin3xy4_state.Any true (fun b T=>lin3f27_fold.rowsRuns [rowV k i b Carry] T) (fun _=>FE)
 | Old s => lin3xy4_state.Old s
 | Law Sl f => lin3xy4_state.Any false (fun b T=>lin3xx7_law.lawRow k i (lim k i b) Sl T) (fun _=>f) end.
Fixpoint convs j (us:list (Z*xstate)) : list (Z*lin3xy4_state.xstate) := match us with nil => nil | (U,st)::us' => (U,conv j st)::convs (S j) us' end.
Lemma conv_carry i st : lin3xy4_state.xCarry (conv i st)=xCarry st.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma conv_row i b st T : lin3xy4_state.xrowB k i b (conv i st) T=xrowB k i b st T.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma convs_tape us : forall j b T,lin3xy4_state.xrowsB k j b (convs j us) T=xrowsB k j b us T.
Proof. induction us as [|[U st] us IH];intros j b T;[reflexivity|]. cbn [convs lin3xy4_state.xrowsB xrowsB]. rewrite conv_row,conv_carry,IH. reflexivity. Qed.
Lemma convs_len us : forall j,length (convs j us)=length us.
Proof. induction us as [|[U st] us IH];intro j;[reflexivity|]. cbn [convs length]. rewrite IH. reflexivity. Qed.
Lemma conv_fact i st : 7<=k -> i+5<=k -> GoodW k i st -> lin3xy4_state.xFact k i (conv i st).
Proof.
 intros K I G. destruct (xCarry st) eqn:C.
 - pose proof (carry_wide k i st G C) as W. rewrite (carry_is _ C). exact (lin3xy4_rows.any_wide n0 i K I W).
 - pose proof (good_calm k i st G C) as ((U13 & Gx) & _). pose proof (lin3xx7_cover.factX k i st (conj U13 Gx)) as F. destruct st as [s|Sl f].
   + assert (Ns:s<>Reg Carry) by (intro E;rewrite E in C;discriminate C). destruct s as [s|];[destruct s;try exact (conj F Ns);destruct (Ns eq_refl)|exact (conj F Ns)].
   + destruct Gx as (Lf & E3). exact (lin3xy4_rows.any_law n0 i Sl f K ltac:(lia) Lf E3).
Qed.
Lemma convs_facts sts len : forall j,7<=k -> j+len+4<=k -> (forall i,j<=i<j+len -> GoodW k i (sts i)) -> lin3xy4_state.xFacts k j (convs j (rowsX k sts j len)).
Proof.
 induction len as [|len IH];intros j K J G;[exact Logic.I|]. rewrite lin3xx7_grow.rowsX_S. cbn [convs lin3xy4_state.xFacts].
 pose proof (lin3xw3_low.no_low13 k (k-7) j ltac:(lia) ltac:(lia)) as U13.
 split;[exact (conv_fact j _ K ltac:(lia) (G j ltac:(lia)))|]. split;[reflexivity|]. split;[lia|]. exact (IH (S j) K ltac:(lia) (fun i I=>G i ltac:(lia))).
Qed.
Lemma convs_linked sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ rU k (S i)<rM k (S i)) -> lin3xy4_pass.linked k j (convs j (rowsX k sts j len)).
Proof.
 induction len as [|len IH];intros j A;[exact Logic.I|]. rewrite lin3xx7_grow.rowsX_S. cbn [convs lin3xy4_pass.linked]. rewrite conv_carry. split.
 - intro C. destruct (A j ltac:(lia) C) as (L & Lt). split;[|exact Lt]. destruct len as [|len];[lia|]. rewrite lin3xx7_grow.rowsX_S. discriminate.
 - apply IH. intros i I C. destruct (A i ltac:(lia) C) as (L & Lt). split;[lia|exact Lt].
Qed.
Theorem pass_W z sts : k=z+7 -> (forall i,1<=i<3+z -> GoodW k i (sts i)) -> (forall i,1<=i<3+z -> xCarry (sts i)=true -> S i<3+z /\ rU k (S i)<rM k (S i)) ->
 lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 intros Kz G A R c Start. rewrite <-convs_tape.
 exact (lin3xy4_pass.pass_all (S n0) z (convs 1 (rowsX k sts 1 (2+z))) R c Kz ltac:(rewrite convs_len;exact (lin3xx7_grow.rowsX_len k sts 1 (2+z))) (convs_linked sts (2+z) 1 A) (convs_facts sts (2+z) 1 ltac:(lia) ltac:(lia) (fun i I=>G i I)) Start).
Qed.
End Walk.
