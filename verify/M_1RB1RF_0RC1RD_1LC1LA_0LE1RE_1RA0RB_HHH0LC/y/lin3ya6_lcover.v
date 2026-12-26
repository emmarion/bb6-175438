(* lin3ya6_lcover (stage lin3ya6): THE ROWS COVER WITH LEANING ROWS (lin3xv6_cover with the row state Lean of lin3xv4 added).
     leans k j : the price at row j's date is between 8 and 10.66 tops, at an even date from 8.67 tops, and the date is at least two before the deadline;
     kindE     : Lean if it leans, else the kind of lin3xv6_kind;
     GAP_missL : what stays of GAP_miss: price above AP and under the toll and ( price < 8 X (a strip of 3 P + 12), or above 10.66 X, or an even date under 8.67 X, or the date just before the deadline );
     rowsE_walk : rows walk as one map, any mixture;   rows_coverL : arrival and rows for every root, or ROWGAPL;   rows_cover_againL : the same for the occupied root at C = 3 mod 4,
                 row two paid, unpaid or leaning; two gaps of its own: row two paid and tall with marker 0 gone (lin3xv6_cover.GAP_again_tall), row two leaning with marker 0 gone (GAP_again_lean).
     gapL_in   : ROWGAPL is inside lin3xv6_cover.ROWGAP.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Definition leanb (k j:nat) : bool := (Nat.ltb (S (rU k j)) (rM k j) && (8*top k j<=?price k j)%Z && (100*price k j<=?1066*top k j)%Z && (Nat.odd (rU k j) || (867*top k j<=?100*price k j)%Z))%bool.
Definition leans (k j:nat) : Prop := S (rU k j)<rM k j /\ (8*top k j<=price k j)%Z /\ (100*price k j<=1066*top k j)%Z /\ (rU k j mod 2=0 -> (867*top k j<=100*price k j)%Z).
Lemma leanb_iff k j : leanb k j=true <-> leans k j.
Proof.
 unfold leanb,leans. rewrite !Bool.andb_true_iff,Bool.orb_true_iff,Nat.ltb_lt,!Z.leb_le. split.
 - intros (((A & B) & D) & E). split;[exact A|split;[exact B|split;[exact D|]]]. intro Ev. destruct E as [O|E];[|exact E]. exfalso. apply Nat.odd_spec in O. destruct O as (a & Ea). pose proof (Nat.div_mod_eq (rU k j) 2). lia.
 - intros (A & B & D & E). split;[exact (conj (conj A B) D)|]. destruct (Nat.odd (rU k j)) eqn:O;[left;reflexivity|right]. apply E.
   rewrite <-Nat.negb_even in O. apply Bool.negb_false_iff in O. apply Nat.even_spec in O. destruct O as (a & Ea). symmetry. apply (Nat.mod_unique _ 2 a 0);lia.
Qed.
Lemma leans_dec k j : leans k j \/ ~leans k j.
Proof. destruct (leanb k j) eqn:E;[left;exact (proj1 (leanb_iff k j) E)|right;intro H;rewrite (proj2 (leanb_iff k j) H) in E;discriminate E]. Qed.
Definition kindE (k j:nat) : estate := if leanb k j then Lean else Reg (kindOf k j).
Lemma kindE_lean k j : leans k j -> kindE k j=Lean. Proof. intro H. unfold kindE. rewrite (proj2 (leanb_iff k j) H). reflexivity. Qed.
Lemma kindE_reg k j : ~leans k j -> kindE k j=Reg (kindOf k j). Proof. intro H. unfold kindE. destruct (leanb k j) eqn:E;[exfalso;exact (H (proj1 (leanb_iff k j) E))|reflexivity]. Qed.
Lemma toll_over k j : 7<=k -> j+4<=k -> (100*price k j<=1066*top k j)%Z -> (price k j<rowToll k j)%Z.
Proof.
 intros K J H. pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3xu0_row.row_wide k j K J) as W.
 pose proof (tops _ W) as T4. unfold rowToll,top in *. assert (B:(65536*(Z.of_nat (dP (rD k j))+2)<4^Z.of_nat (dP (rD k j)))%Z) by exact (lin3w11_rows.size_pow _ (proj1 Rs)). lia.
Qed.
Lemma paid_reg k j : 7<=k -> j+4<=k -> paid k j -> kindE k j=Reg Paid.
Proof. intros K J (N & T). rewrite kindE_reg;[rewrite (proj2 (kind_paid k j) (conj N T));reflexivity|]. intros (_ & _ & H & _). pose proof (toll_over k j K J H). lia. Qed.
Lemma tie_reg k j : rU k j=rM k j -> kindE k j=Reg Tie.
Proof. intro E. rewrite kindE_reg;[rewrite (proj2 (tie_kind k j) E);reflexivity|]. intros (H & _). lia. Qed.
(* THE GAPS *)
Definition row_missL (k j:nat) : Prop := row_miss k j /\ ~leans k j.
Definition carriesL (k j:nat) : Prop := carries k j /\ ~leans k j.
Definition GAP_missL (k:nat) : Prop := exists j,j+5<=k /\ row_missL k j.
Definition GAP_carry_upL (k:nat) : Prop := exists j,2<=j /\ j+5<=k /\ carriesL k j.
Definition GAP_carry_nextL (k:nat) : Prop := exists j,j<=1 /\ carriesL k j /\ ~paid k (S j).
Definition GAP_carry_tallL (k:nat) : Prop := exists j,j<=1 /\ carriesL k j /\ paid k (S j) /\ gone_tall k (S j).
Definition ROWGAPL (k:nat) : Prop := GAP_missL k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ GAP_two_tie k \/ GAP_carry_upL k \/ GAP_carry_nextL k \/ GAP_carry_tallL k \/ ROWGAP_date k.
Definition GAP_again_lean (k:nat) : Prop := leans k 0 /\ (AP (dP (rD k 0))<valueAt (rD k 0) (rR k 0) (rM k 0) 0)%Z.
(* what stays of GAP_miss, in numbers *)
Theorem missL_form k j : row_missL k j -> (AP (dP (rD k j))<price k j<rowToll k j)%Z /\
 ((price k j<8*top k j)%Z \/ (1066*top k j<100*price k j)%Z \/ (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z) \/ S (rU k j)=rM k j).
Proof.
 intros ((Lt & B) & N). split;[exact B|]. destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E];[tauto|]. destruct (Z_lt_ge_dec (price k j) (8*top k j)) as [E1|E1];[tauto|].
 destruct (Z_lt_ge_dec (1066*top k j) (100*price k j)) as [E2|E2];[tauto|]. do 2 right. left.
 destruct (Nat.eq_dec (rU k j mod 2) 0) as [Ev|Od].
 - split;[exact Ev|]. destruct (Z_lt_ge_dec (100*price k j) (867*top k j)) as [E3|E3];[exact E3|]. exfalso. apply N. split;[lia|split;[lia|split;[lia|intros _;lia]]].
 - exfalso. apply N. split;[lia|split;[lia|split;[lia|intro Ev;exfalso;exact (Od Ev)]]].
Qed.
Theorem gapL_in k : ROWGAPL k -> ROWGAP k.
Proof.
 intro G. unfold ROWGAPL in G. unfold ROWGAP. destruct G as [(j & J & (M & _))|[G|[G|[G|[G|[(j & J2 & J & (M & _))|[(j & J & (M & _) & P)|[(j & J & (M & _) & P)|G]]]]]]]];
  [left;exists j;exact (conj J M)|right;left;exact G|do 2 right;left;exact G|do 3 right;left;exact G|do 4 right;left;exact G|do 5 right;left;exists j;exact (conj J2 (conj J M))|do 6 right;left;exists j;exact (conj J (conj M P))|
   do 7 right;left;exists j;exact (conj J (conj M P))|do 8 right;exact G].
Qed.
(* ONE ROW *)
Definition GoodE (k j:nat) : Prop := 13<=rU k j /\ (~leans k j -> Good k j) /\ eFact k j (kindE k j) /\ (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Theorem fact_ofE k j : 7<=k -> j+4<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 row_low k j \/ row_missL k j \/ row_edge k j \/ row_high2 k j \/ row_high0 k j \/ GoodE k j.
Proof.
 intros K J Cb H. pose proof (zero_low k j K J Cb H) as Z0. destruct (leans_dec k j) as [L|L].
 - destruct (Nat.lt_ge_cases (rU k j) 13) as [G|G13];[left;exact G|]. pose proof L as (Jm & A & B & D).
   do 5 right. split;[exact G13|]. split;[intro N;contradiction|]. split;[|exact Z0]. rewrite (kindE_lean k j L). cbn [eFact]. unfold LeanF. cbv zeta.
   exact (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) G13) (conj A (conj B (conj D (saved_pos k j (rM k j-1) K J ltac:(lia) Z0)))))).
 - destruct (fact_of k j K J Cb H) as [G|[G|[G|[G|[G|(U13 & F)]]]]];[left;exact G|right;left;exact (conj G L)|do 2 right;left;exact G|do 3 right;left;exact G|do 4 right;left;exact G|].
   do 5 right. split;[exact U13|]. split;[intros _;exact (conj U13 (conj F Z0))|]. split;[rewrite (kindE_reg k j L);exact F|exact Z0].
Qed.
Lemma good_reg k j s : GoodE k j -> kindE k j=Reg s -> s=kindOf k j /\ Good k j.
Proof.
 intros (_ & B & _) E. destruct (leans_dec k j) as [L|L];[rewrite (kindE_lean k j L) in E;discriminate E|]. rewrite (kindE_reg k j L) in E. injection E as <-. exact (conj eq_refl (B L)).
Qed.
(* the walk of one row, its deadline raised (b) or not *)
Definition RW (k j:nat) (b:bool) (f:lin3f27_link.front) : Prop := forall lo hi,Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+erowG k j b (kindE k j)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (enextS f (Z.of_nat (rU k j)) (kindE k j),3) lo hi (erowG k j b (kindE k j)) 1 (erowB k j b (kindE k j)).
Lemma rw_link k j b f s : kindE k j=Reg s -> lin3ya8_z_xt0_tall.linkAt (10+Z.of_nat j)%Z (rowV k j b s) (f,3) (nextS f (Z.of_nat (rU k j)) s,3) -> RW k j b f.
Proof.
 intros E L lo hi Lo Hi. rewrite E in Hi|-*. cbn [erowG erowB enextS] in Hi|-*. pose proof (rowV_size k j b s) as Sz.
 pose proof (lin3ya8_z_xv4_state.link_walk (10+Z.of_nat j)%Z (rowV k j b s) _ _ lo hi L) as W. cbv zeta in W. rewrite Sz in W. exact (W Lo Hi).
Qed.
Theorem rw_lean k j b f : 7<=k -> j+4<=k -> GoodE k j -> leans k j -> (b=true -> (valueAt (rD k j) (rR k j) (rM k j) 0<=AP (dP (rD k j)))%Z) -> RW k j b f.
Proof.
 intros K J (U13 & Bg & F & Z0) L Rs lo hi Lo Hi. rewrite (kindE_lean k j L) in F,Hi|-*. cbn [erowG erowB enextS eFact] in F,Hi|-*. rewrite <-(next_lean (rU k j) _ eq_refl).
 pose proof F as (Jm & _ & _ & _ & _ & Last).
 refine (lin3ya8_z_xv4_link.lean_walk (rD k j) (rR k j) (rU k j) (lim k j b) (S j) (lean_date k j K J (lim k j b) F ltac:(unfold lim;destruct b;lia) _) _ f lo hi (proj1 (rok j)) (proj2 (rok j)) Lo Hi).
 exact (lim_pos k j b K J ltac:(lia) Last Rs).
Qed.
Lemma rw_plain k j f : 7<=k -> j+4<=k -> GoodE k j -> RW k j false f.
Proof.
 intros K J G. destruct (leans_dec k j) as [L|L];[exact (rw_lean k j false f K J G L ltac:(discriminate))|].
 destruct (good_reg k j _ G (kindE_reg k j L)) as (_ & Gd). exact (rw_link k j false f _ (kindE_reg k j L) (link_of k j false f K J Gd ltac:(discriminate))).
Qed.
Lemma rw_paid k j f : 7<=k -> j+4<=k -> GoodE k j -> kindE k j=Reg Paid -> raisedOK k j -> ~gone_tall k j -> f<>FV -> RW k j true f.
Proof.
 intros K J G E Rs Ng Nf. destruct (good_reg k j _ G E) as (P & Gd). apply (rw_link k j true f _ E). rewrite P. exact (link_of k j true f K J Gd (fun _=>conj (eq_sym P) (conj Rs (conj Ng Nf)))).
Qed.
(* ANY STRETCH *)
Definition rowsE (k j len:nat) : list (Z*estate) := List.map (fun i=>(Z.of_nat (rU k i),kindE k i)) (List.seq j len).
Lemma rowsE_S k j len : rowsE k j (S len)=(Z.of_nat (rU k j),kindE k j)::rowsE k (S j) len. Proof. reflexivity. Qed.
Lemma rowsE_len k j len : length (rowsE k j len)=len. Proof. unfold rowsE. rewrite List.map_length,List.seq_length. reflexivity. Qed.
Theorem factsE_K k : forall len j,(forall i,j<=i<j+len -> GoodE k i) -> eFacts k j (rowsE k j len).
Proof.
 induction len as [|len IH];intros j G;[exact Logic.I|]. rewrite rowsE_S. cbn [eFacts]. destruct (G j ltac:(lia)) as (U13 & _ & F & _).
 split;[exact F|]. split;[reflexivity|]. split;[lia|]. apply IH. intros i I. apply G. lia.
Qed.
Lemma noneE k : forall len j,(forall i,j<=i<j+len -> kindE k i<>Reg Carry) -> List.forallb (fun p=>negb (eCarry (snd p))) (rowsE k j len)=true.
Proof.
 induction len as [|len IH];intros j H;[reflexivity|]. rewrite rowsE_S. cbn [List.forallb snd]. apply andb_true_intro. split;[|apply IH;intros i I;apply H;lia].
 specialize (H j ltac:(lia)). destruct (kindE k j) as [s|];[|reflexivity]. destruct s;try reflexivity. exfalso. exact (H eq_refl).
Qed.
Theorem rowsE_walk k : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodE k i) ->
 (forall i,j<=i -> S i<j+len -> kindE k i=Reg Carry -> kindE k (S i)=Reg Paid /\ ~gone_tall k (S i)) -> (0<len -> RW k j b f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+erowsG k j b (rowsE k j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (elast f (rowsE k j len),3) lo hi (erowsG k j b (rowsE k j len)) len (erowsB k j b (rowsE k j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _)|].
 rewrite rowsE_S in Hi|-*. cbn [erowsG erowsB elast] in Hi|-*. set (st:=kindE k j) in *. set (f1:=enextS f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RW in R0. fold st f1 in R0.
 destruct len as [|len].
 - cbn [rowsE List.seq List.map erowsG erowsB elast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RW k (S j) (eCarry st) f1).
   { destruct (eCarry st) eqn:Ec;[|exact (rw_plain k (S j) f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     assert (E:kindE k j=Reg Carry) by (unfold st in Ec;destruct (kindE k j) as [s|];[destruct s;try discriminate Ec;reflexivity|discriminate Ec]).
     destruct (Ca j (le_n _) ltac:(lia) E) as (P1 & Ng). pose proof (proj1 (proj2 (proj2 (G j ltac:(lia))))) as Fj. rewrite E in Fj. cbn [eFact] in Fj.
     apply (rw_paid k (S j) f1 K ltac:(lia) (G (S j) ltac:(lia)) P1 (carry_raises k j K ltac:(lia) Fj) Ng). unfold f1,st. rewrite E. discriminate. }
   pose proof (IH (S j) (eCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Local Notation rows := (rowsE k 0 (3+z)).
Local Notation ups := (rowsE k 2 (S z)).
Lemma m2 : 2<=z. Proof. exact (z2 n0 z Kz Z1 Rg). Qed.
Lemma m7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem all_goodE len : len+4<=k -> (forall i,i<len -> GoodE k i) \/ GAP_missL k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ ROWGAP_date k.
Proof.
 pose proof m7 as K. pose proof (c24 n0 z Kz) as C2. induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (fact_ofE k len K ltac:(lia) C2 H) as [A|[A|[A|[A|[A|F]]]]];
  [do 5 right;left;exists len;exact (conj J A)|right;left;exists len;exact (conj J A)|do 2 right;left;exists len;exact (conj J A)|do 3 right;left;exists len;exact (conj J A)|do 4 right;left;exists len;exact (conj J A)|].
 left. intros i I. destruct (Nat.eq_dec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Lemma carryE_iff j : kindE k j=Reg Carry <-> carriesL k j.
Proof.
 unfold carriesL. destruct (leans_dec k j) as [L|L].
 - rewrite (kindE_lean k j L). split;[discriminate|intros (_ & N);contradiction].
 - rewrite (kindE_reg k j L). split;[intro E;injection E as E;exact (conj (proj1 (kind_carry k j) E) L)|intros (A & _);rewrite (proj2 (kind_carry k j) A);reflexivity].
Qed.
Lemma carryE_dec j : kindE k j=Reg Carry \/ kindE k j<>Reg Carry.
Proof. destruct (kindE k j) as [s|];[destruct (kind_dec s Carry) as [->|N];[left;reflexivity|right;intro E;injection E as E;exact (N E)]|right;discriminate]. Qed.
Theorem none_upE len : 2+len+4<=k -> (forall i,2<=i<2+len -> kindE k i<>Reg Carry) \/ GAP_carry_upL k.
Proof.
 induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 destruct (carryE_dec (2+len)) as [E|E];[right;exists (2+len);split;[lia|split;[lia|exact (proj1 (carryE_iff _) E)]]|].
 left. intros i I. destruct (Nat.eq_dec i (2+len)) as [->|Ne];[exact E|exact (G i ltac:(lia))].
Qed.
Definition CleanE : Prop := (forall i,i<3+z -> GoodE k i) /\ (forall i,2<=i<3+z -> kindE k i<>Reg Carry) /\ (forall j,j<=1 -> kindE k j=Reg Carry -> kindE k (S j)=Reg Paid /\ ~gone_tall k (S j)) /\
 rU k 0<>rM k 0 /\ topDates k.
Theorem clean_orE : CleanE \/ ROWGAPL k.
Proof.
 pose proof m7 as K. destruct (all_goodE (3+z) ltac:(lia)) as [G|G];[|right;unfold ROWGAPL;tauto]. destruct (none_upE (S z) ltac:(lia)) as [N|N];[|right;unfold ROWGAPL;tauto].
 destruct (Nat.eq_dec (rU k 0) (rM k 0)) as [T|T];[right;unfold ROWGAPL,GAP_two_tie;tauto|].
 destruct (top_dec n0 z Kz Z1 Rg) as [D|D];[|right;unfold ROWGAPL,ROWGAP_date;tauto].
 assert (One:forall j,j<=1 -> (kindE k j=Reg Carry -> kindE k (S j)=Reg Paid /\ ~gone_tall k (S j)) \/ ROWGAPL k).
 { intros j J. destruct (carryE_dec j) as [E|E];[|left;intro H;contradiction]. pose proof (proj1 (carryE_iff _) E) as Cj.
   destruct (kind_dec (kindOf k (S j)) Paid) as [P|P].
   - pose proof (proj1 (kind_paid _ _) P) as P1. destruct (tall_dec k (S j)) as [Q|Q];[right|left;intros _;exact (conj (paid_reg k (S j) K ltac:(lia) P1) Q)].
     unfold ROWGAPL. do 7 right. left. exists j. exact (conj J (conj Cj (conj P1 Q))).
   - right. unfold ROWGAPL. do 6 right. left. exists j. split;[exact J|]. split;[exact Cj|]. intro Q. exact (P (proj2 (kind_paid _ _) Q)). }
 destruct (One 0 ltac:(lia)) as [A0|A0];[|right;exact A0]. destruct (One 1 ltac:(lia)) as [A1|A1];[|right;exact A1].
 left. split;[exact G|]. split;[intros i I;apply N;lia|]. split;[intros [|[|j]] J;[exact A0|exact A1|lia]|]. exact (conj T D).
Qed.
(* the arrival over rows three and up *)
Definition upB : list run->list run := match kindE k 1 with
 | Reg Carry => fun R=>rowsRuns [rowV k 1 false Carry;rowV k 2 true Paid] (erowsB k 3 false (rowsE k 3 z) R) | _ => erowsB k 1 false (rowsE k 1 (2+z)) end.
Lemma upB_is X : (kindE k 1=Reg Carry -> kindE k 2=Reg Paid) -> upB X=erowsB k 1 false (rowsE k 1 (2+z)) X.
Proof.
 intro H. unfold upB. destruct (kindE k 1) as [s|] eqn:E;[|reflexivity]. destruct s;try reflexivity. specialize (H eq_refl).
 change (2+z) with (S (S z)). rewrite !rowsE_S,E,H. cbn [erowsB eCarry isCarry erowB]. change ([rowV k 1 false Carry;rowV k 2 true Paid]) with ([rowV k 1 false Carry]++[rowV k 2 true Paid]). rewrite lin3f34_rows.rowsRuns_app. reflexivity.
Qed.
Theorem pass_ups : CleanE -> lin3xv4_entry.PassL n0 z (erowsB k 1 false (rowsE k 1 (2+z))).
Proof.
 intros (G & N & A & _). pose proof m7 as K. assert (Fs:eFacts k 1 (rowsE k 1 (2+z))) by (apply factsE_K;intros i I;apply G;lia).
 destruct (carryE_dec 1) as [E|E].
 - destruct (A 1 (le_n _) E) as (P & _). pose proof (upB_is) as U. intros R c Start. rewrite <-(U R (fun _=>P)). unfold upB. rewrite E.
   change (2+z) with (S (S z)) in Fs. rewrite !rowsE_S,E,P in Fs. cbn [eFacts eFact] in Fs. destruct Fs as (F3 & _ & _ & F4 & _ & _ & F5).
   exact (pass_carryL n0 z Kz Z1 _ (rowsE_len k 3 z) (noneE k z 3 (fun i I=>N i ltac:(lia))) F3 F4 F5 R c Start).
 - change (2+z) with (S (S z)) in Fs|-*. rewrite rowsE_S in Fs|-*. exact (lin3xv4_entry.pass_mixed n0 z Kz Z1 _ _ _ (rowsE_len k 2 (S z)) (noneE k (S z) 2 (fun i I=>N i ltac:(lia))) E Fs).
Qed.
Lemma rows_head b X : kindE k 0<>Reg Carry -> erowsB k 0 b rows X=erowB k 0 b (kindE k 0) (erowsB k 1 false (rowsE k 1 (2+z)) X).
Proof.
 intro E. change (3+z) with (S (2+z)). rewrite rowsE_S. cbn [erowsB]. destruct (kindE k 0) as [s|];[|reflexivity]. destruct s;try reflexivity. exfalso. exact (E eq_refl).
Qed.
Lemma rows_bare b X : kindE k 0=Reg Carry -> kindE k 1=Reg Paid -> erowsB k 0 b rows X=rowsRuns [rowV k 0 b Carry] (rowsRuns [rowV k 1 true Paid] (erowsB k 2 false ups X)).
Proof. intros E P. change (3+z) with (S (S (S z))). rewrite (rowsE_S k 0),(rowsE_S k 1),E,P. reflexivity. Qed.
Lemma ext_B B B1 : (forall X,B X=B1 X) -> EntryBL n0 z B -> EntryBL n0 z B1.
Proof. intros E H src Start Nx. destruct (H src Start Nx) as (c & X & R1 & Top & At). exists c,X. rewrite <-E. exact (conj R1 (conj Top At)). Qed.
Theorem clean_entryE : CleanE -> EntryBL n0 z (erowsB k 0 false rows).
Proof.
 intro Cl. pose proof (pass_ups Cl) as Ps. pose proof Cl as (G & N & A & T & _). pose proof m7 as K. pose proof (proj1 (proj2 (proj2 (G 0 ltac:(lia))))) as F0.
 destruct (carryE_dec 0) as [E|E].
 - destruct (A 0 ltac:(lia) E) as (P & _). apply (ext_B _ _ (fun X=>eq_sym (rows_bare false X E P))). rewrite E in F0. pose proof (proj1 (proj2 (proj2 (G 1 ltac:(lia))))) as F1'. rewrite P in F1'. cbn [eFact] in F0,F1'.
   apply (entry_carryL n0 z Kz Z1 (erowsB k 2 false ups) F0 F1'). change (2+z) with (S (S z)) in Ps. rewrite rowsE_S,P in Ps. exact Ps.
 - apply (ext_B _ _ (fun X=>eq_sym (rows_head false X E))). destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (entry_lean n0 z Kz Z1 _ F0 Ps).
   + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*.
     apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) (fun H=>T (proj1 (tie_kind _ _) H)) (fun H=>E (f_equal Reg H)) F0) Ps).
Qed.
(* THE LAST FRONT *)
Lemma elast_app us vs : forall f,elast f (us++vs)=elast (elast f us) vs.
Proof. induction us as [|[U st] us IH];intro f;[reflexivity|]. exact (IH _). Qed.
Lemma rowsE_app j a b : rowsE k j (a+b)=rowsE k j a++rowsE k (j+a) b.
Proof. unfold rowsE. rewrite List.seq_app,List.map_app. reflexivity. Qed.
Lemma last_f1E f : CleanE -> elast f rows=F1.
Proof.
 intros (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof m7 as K. replace (3+z) with (z+3) by lia. rewrite rowsE_app,elast_app. generalize (elast f (rowsE k 0 z)). intro g. rewrite Nat.add_0_l.
 change 3 with (S (S (S 0))). rewrite !rowsE_S. cbn [elast rowsE List.seq List.map].
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (G z ltac:(lia)) as (Ua & _). destruct (G (S z) ltac:(lia)) as (Ub & _ & Fb & _). destruct (G (S (S z)) ltac:(lia)) as (Uc & _).
 assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
 assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
 assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
 assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity).
 assert (Fa:enextS g (Z.of_nat (rU k z)) (kindE k z)<>F1).
 { destruct D3 as [E3|E3];[rewrite (tie_reg k z E3)|rewrite (paid_reg k z K ltac:(lia) E3)];cbn [enextS nextS];rewrite S0;[destruct g|];discriminate. }
 assert (Fb1:forall h,h<>F1 -> enextS h (Z.of_nat (rU k (S z))) (kindE k (S z))=F1).
 { intros h H. destruct (kindE k (S z)) as [s|];[|cbn [enextS];unfold leanNext;rewrite M3;reflexivity]. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct s;cbn [enextS nextS];rewrite ?S1;try reflexivity.
   - destruct h;try reflexivity. exfalso. exact (H eq_refl).
   - unfold lin3xe2_num.oddFront. rewrite M3. reflexivity.
   - cbn [eFact] in Fb. destruct Fb as (_ & M4 & _). lia. }
 rewrite (Fb1 _ Fa),(tie_reg k (S (S z)) D4). cbn [enextS nextS]. rewrite S2. reflexivity.
Qed.
Lemma elowE : CleanE -> lin3xv4_prod.elow rows=true.
Proof. intros (_ & N & _). unfold lin3xv4_prod.elow. change (3+z) with (S (S (S z))). rewrite !rowsE_S. cbn [List.skipn]. exact (noneE k (S z) 2 (fun i I=>N i ltac:(lia))). Qed.
(* THE ROWS, row two's walk given *)
Theorem clean_rowsE b f : CleanE -> RW k 0 b f -> RowsL n0 z f (erowsB k 0 b rows).
Proof.
 intros Cl Rw. pose proof Cl as (G & N & A & _). pose proof m7 as K.
 assert (Fs:eFacts k 0 rows) by (apply factsE_K;intros i I;apply G;lia).
 pose proof (rowsE_walk k K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) ltac:(intros i _ I E;destruct (Nat.le_gt_cases i 1) as [L|L];[exact (A i L E)|exfalso;exact (N i ltac:(lia) E)]) (fun _=>Rw)) as W.
 rewrite (last_f1E f Cl) in W. exists (erowsG k 0 b rows),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (lin3xv4_prod.egrow n0 rows K 0 b Fs) as Gr. rewrite rowsE_len in Gr. pose proof (lin3xv4_prod.ecosts_low n0 b rows (elowE Cl)) as Co. pose proof (lin3ya8_z_xu0_level.sum_small n0 z Kz m2) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
Theorem rows_coverL : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ ROWGAPL k.
Proof.
 destruct clean_orE as [Cl|G];[left|right;exact G]. exists (erowsB k 0 false rows). split;[exact (clean_entryE Cl)|]. intro f. apply (clean_rowsE false f Cl).
 apply rw_plain;[exact m7|pose proof m7;lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_cover_againL : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ ROWGAPL k \/ (paid k 0 /\ GAP_again_tall k) \/ GAP_again_lean k.
Proof.
 intros M X. pose proof m7 as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orE as [Cl|G];[|right;left;exact G].
 pose proof Cl as (G & N & A & T & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (proj1 (proj2 (proj2 G0))) as F0.
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs. assert (T1:kindOf k 0<>Tie) by (intro H;exact (T (proj1 (tie_kind _ _) H))).
 assert (Ag:forall X,again k (erowsB k 0 false rows X) (erowsB k 0 true rows X)).
 { intro Y. destruct (carryE_dec 0) as [E|E].
   - destruct (A 0 ltac:(lia) E) as (P & _). rewrite !(rows_bare _ Y E P). rewrite E in F0. exact (carry_again n0 z Kz _ M F0).
   - rewrite !(rows_head _ Y E). destruct (leans_dec k 0) as [L|L].
     + rewrite (kindE_lean k 0 L) in F0|-*. exact (lean_again n0 z Kz Z1 _ F0).
     + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*. pose proof (fun H=>E (f_equal Reg H)) as Nc.
       exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) T1 Nc F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M T1 Nc F0)). }
 assert (Done:RW k 0 true FE -> exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1).
 { intro R. exists (erowsB k 0 false rows),(erowsB k 0 true rows). split;[exact (with_again n0 z _ _ (clean_entryE Cl) Ag)|exact (clean_rowsE true FE Cl R)]. }
 destruct (leans_dec k 0) as [L|L].
 - destruct (Z_le_gt_dec (valueAt (rD k 0) (rR k 0) (rM k 0) 0) (AP (dP (rD k 0)))) as [V|V];[|do 3 right;split;[exact L|lia]].
   left. apply Done. exact (rw_lean k 0 true FE K ltac:(lia) G0 L (fun _=>V)).
 - pose proof (kindE_reg k 0 L) as E. destruct (kind_dec (kindOf k 0) Paid) as [P|P].
   + destruct (tall_dec k 0) as [Q|Q];[do 2 right;left;exact (conj (proj1 (kind_paid k 0) P) Q)|]. left. apply Done. apply (rw_paid k 0 FE K ltac:(lia) G0);[rewrite E,P;reflexivity|exact Rs|exact Q|discriminate].
   + left. apply Done. rewrite E in F0. cbn [eFact] in F0.
     assert (Ls:lin3ya6_gone.lowS (kindOf k 0)=true) by (unfold kindOf in P,T1|-*;destruct (rU k 0=?rM k 0);[exfalso;exact (T1 eq_refl)|];destruct (rowToll k 0<=?price k 0)%Z;[exfalso;exact (P eq_refl)|];destruct (Nat.odd (rU k 0));[reflexivity|];destruct (rU k 0 mod 4=?2);reflexivity).
     exact (rw_link k 0 true FE _ E (lin3ya6_gone.raise_low k 0 K ltac:(lia) (kindOf k 0) _ FE Ls F0 eq_refl Rs ltac:(discriminate))).
Qed.
End Cover.
