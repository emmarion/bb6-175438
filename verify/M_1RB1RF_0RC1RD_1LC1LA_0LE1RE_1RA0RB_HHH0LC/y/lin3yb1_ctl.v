(* lin3yb1_ctl (stage lin3yb1, by hand): A CHECK THAT A LEVEL IS IN NO GAP, from a list of dates, and its use on two real line levels.
   datesT k mZ L : at every row the listed date u has the price of the date before it well under the ceiling (tight, at the corner marker 5+2h), and either u is the deadline or the toll is paid at u and u >= 32k+1609;
   the top dates are 838, 207, 49 and row two's date is under m.   dates_sound : then the list is the level's dates lU, and no disjunct of ownGap holds.
   paid_root : a record whose root is a fact of the level and Ordinary pays at rootC k, so no root gap holds.   out_of_gaps : both together.
   Conclusions: not rootGap k, not rowsGapL k.  CONTROL, no new level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb1_date lin3yb1_own lin3yb1_root lin3yb1_kind lin3yb1_cover lin3yb1_line lin3w48_fast lin3ex6u_fast lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3w48_c_x21_safe lin3w48_c_x12_line lin3x21_safe lin3x12_line lin3w11_mass lin3w11_rows lin3h78_wide lin3exv_rows lin3e40_w4 lin3e38_lvl lin3e304_many lin3e227_upper lin3e9_unit lin3xg2_level lin3xg2_root lin3xe5_level lin3x07_site lin3e39_inst lin3e555_order lin3e565_tail lin3e27_geo.
From Coq Require Import List Arith ZArith Bool Lia.
From L3 Require Import lin3e221_loop lin3y01h_cap lin3w48_fast lin3ex6u_base.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lG := lin3yb1_date.lG.
Local Notation lP := lin3yb1_date.lP.
Local Notation lOk := lin3yb1_date.lOk.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation third := lin3e565_tail.thirdLength.
Lemma PL_next k i : PL k (S i)=4*PL k i+8. Proof. reflexivity. Qed.
Local Opaque lamT kapT massR PL lin3w11_mass.KU lin3w11_mass.KL Z.pow.
(* one row, table index i *)
Definition numRow (k i u d:nat) : Prop := 9<=u<=d /\ lin3x21_safe.tightL k i (u-1) (5+2*third u) /\ (u=d \/ (lin3x12_line.highL k i u (u/2) /\ 32*k+1609<=u)).
Section Row.
Variables (k i:nat).
Hypothesis K : 7<=k.
Local Notation l := (lamT (S i)).
Local Notation P := (Z.of_nat (PL k (S (S i)))).
Lemma tight_low u a : lin3x21_safe.tightL k i u a -> (lG k i u a<16336*threshold k (S i))%Z.
Proof.
 intro T. pose proof (lin3e40_w4.lamT_ge (S i)) as L. pose proof (lin3w11_rows.mass_up k i (gainAt l u a) 5 16336 K ltac:(lia) (lin3w11_rows.gain_nn _ _ _ L) T) as M.
 pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i K)) as Sz. pose proof (proj1 (lin3exv_rows.kap_small k (S i) K)) as Kp.
 unfold lin3yb1_date.lG,threshold,lin3e27_geo.vL. cbv zeta.
 pose proof (Z.div_mod (4^P-(12*P+16)) 4 ltac:(discriminate)) as D. pose proof (Z.mod_pos_bound (4^P-(12*P+16)) 4 eq_refl) as B. set (c:=((4^P-(12*P+16))/4)%Z) in *.
 assert (A:((l-1)*(4^P)<=(l-1)*(5*(c+1)-1))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 revert M A Kp L. generalize (gainAt l u a*massR k i)%Z (kapT k (S i)). clear. intros g kp M A Kp L. replace ((l-1)*(5*(c+1)-1))%Z with (5*((l-1)*(c+1))-(l-1))%Z in A by ring. lia.
Qed.
Lemma ok_under u a v : lin3x21_safe.tightL k i u a -> a<=u -> v<=u -> v/2<=a -> lOk k i v=true.
Proof.
 intros T A V H. apply lin3yb1_date.ok_mass. eapply Z.le_lt_trans;[|exact (tight_low u a T)]. unfold lin3yb1_date.lG.
 pose proof (lin3e40_w4.lamT_ge (S i)) as L. apply Z.mul_le_mono_nonneg_r;[apply Z.lt_le_incl,lin3w11_mass.massR_pos;lia|].
 apply lin3e555_order.gain_order;[lia| |exact A|exact V|exact H]. apply Nat.Div0.div_le_upper_bound. lia.
Qed.
Lemma high_paid u : lin3x12_line.highL k i u (u/2) -> (lin3e227_upper.tollL (PL k (S (S i)))<=lP k i u)%Z.
Proof.
 intro H. assert (W:exists W,(16336*W=massR k i)%Z).
 { destruct i as [|[|j]];eexists;[exact (lin3x12_line.line_two k K)|exact (lin3x12_line.line_three k K)|exact (lin3x12_line.line_mass k j K)]. }
 destruct W as (W & E). pose proof (lin3x12_line.high_line k i u (u/2) W K E H) as G. pose proof (lin3e40_w4.lamT_ge (S i)) as L.
 pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i K)) as Sz.
 pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf.
 pose proof (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)) as Rg.
 destruct (Z_lt_ge_dec (lP k i u) (lin3e227_upper.tollL (PL k (S (S i))))) as [B|B];[exfalso|lia].
 unfold lP in B. apply lin3yb1_date.x_lt in B. unfold lin3yb1_date.lG in B. rewrite <-E in B. unfold lin3e27_geo.vL in B.
 pose proof (lin3exv_rows.kap_small k (S i) K) as (K0 & K1). 
 assert (Pn:(PL k (S (S i))=4*PL k (S i)+8)%nat) by exact (PL_next k (S i)).
 assert (Q:(4^P=65536*4^(3*Z.of_nat (PL k (S i)))*4^Z.of_nat (PL k (S i)))%Z).
 { rewrite Pn. replace (Z.of_nat (4*PL k (S i)+8)) with (8+3*Z.of_nat (PL k (S i))+Z.of_nat (PL k (S i)))%Z by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 assert (Q3:(1<=4^(3*Z.of_nat (PL k (S i))))%Z) by (pose proof (Z.pow_pos_nonneg 4 (3*Z.of_nat (PL k (S i))) eq_refl ltac:(lia));lia).
 assert (Q1:(65536*4^Z.of_nat (PL k (S i))<=4^P)%Z).
 { rewrite Q. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|lia]. }
 assert (K2:(kapT k (S i)<=(l-1)*4^P)%Z) by (apply (Z.le_trans _ _ _ K1);apply Z.mul_le_mono_nonneg_l;lia).
 assert (T2:((l-1)*lin3e227_upper.tollL (PL k (S (S i)))<=(l-1)*(11*4^P))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (T3:(0<=4^P)%Z) by lia. clear - G B K2 T2 T3 L. revert G B K2 T2 T3. generalize (gainAt l u (u/2)) (4^P)%Z (kapT k (S i)) (lin3e227_upper.tollL (PL k (S (S i)))). intros g x kp t G B K2 T2 T3.
 replace (g*(16336*W))%Z with (16336*(g*W))%Z in B by ring. nia.
Qed.
Lemma date_row m u : numRow k i u (lM k m i) -> lU k m i=u.
Proof.
 intros ((U9 & Ud) & T & H). destruct (lin3yb1_date.date_line k m i) as (A & B & C).
 assert (Bl:forall v,v<u -> lOk k i v=true).
 { intros v V. unfold lin3e565_tail.thirdLength in T. pose proof (Nat.div_mod_eq (u-9) 4) as E. pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)) as M.
   apply (ok_under (u-1) _ v T);[lia|lia|]. pose proof (Nat.div_mod_eq v 2). pose proof (Nat.mod_upper_bound v 2 ltac:(lia)). lia. }
 assert (Ge:u<=lU k m i).
 { destruct (le_lt_dec u (lU k m i)) as [G|G];[exact G|exfalso]. destruct B as [B|B];[lia|]. specialize (Bl _ G). unfold lin3yb1_date.lOk in Bl. apply Z.leb_le in Bl. lia. }
 destruct H as [H|(H & _)];[lia|]. destruct (le_lt_dec (lU k m i) u) as [G|G];[lia|exfalso]. specialize (C _ G). unfold lin3yb1_date.lOk in C. apply Z.leb_le in C.
 pose proof (high_paid u H) as Pd. unfold lin3yb1_date.lCeil,lin3yb1_date.lSz in C.
 pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as Tf. pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i K)) as Sz.
 pose proof (Z.mul_div_le (4^P-(12*P+16)) 4 ltac:(lia)). lia.
Qed.
End Row.
(* all rows *)
Definition numAll (k m:nat) (f:nat->nat) : Prop := (forall i,i+5<=k -> numRow k i (f i) (match i with 0 => S m | S j => third (f j) end)) /\ f 0<m /\ f (k-7)=838 /\ f (k-6)=207 /\ f (k-5)=49.
Theorem nums_out k f : 9<=k -> numAll k (lin3yb1_own.rootM k) f -> ~lin3yb1_line.ownGap k.
Proof.
 intros K (R & Lt & T7 & T6 & T5). set (m:=lin3yb1_own.rootM k) in *.
 assert (Eq:forall i,i+5<=k -> lU k m i=f i /\ lM k m i=match i with 0 => S m | S j => third (f j) end).
 { induction i as [|i IH];intro I.
   - assert (D:lM k m 0=S m) by reflexivity. split;[|exact D]. apply date_row;[lia|]. rewrite D. exact (R 0 I).
   - destruct (IH ltac:(lia)) as (U & _). assert (D:lM k m (S i)=third (f i)) by (rewrite lin3yb1_date.dead_S,U;reflexivity). split;[|exact D]. apply date_row;[lia|]. rewrite D. exact (R (S i) I). }
 assert (Pd:forall i,i+5<=k -> lU k m i<lM k m i -> (lin3e9_unit.AP (lin3yb1_date.lSz k i)<lin3e227_upper.tollL (lin3yb1_date.lSz k i))%Z /\ (lin3e227_upper.tollL (lin3yb1_date.lSz k i)<=lP k i (lU k m i))%Z /\ 32*k+1609<=lU k m i).
 { intros i I J. destruct (Eq i I) as (U & D). destruct (R i I) as (_ & _ & [H|(H & H1)]);[lia|]. rewrite U. split;[|split;[exact (high_paid k i ltac:(lia) _ H)|exact H1]].
   unfold lin3yb1_date.lSz. pose proof (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)) as Rg. pose proof (lin3h78_wide.toll_form _ Rg). pose proof (lin3h78_wide.ap_form _ Rg). pose proof (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i ltac:(lia))). lia. }
 unfold lin3yb1_line.ownGap. cbv zeta. fold m. intros [G|[G|[G|[G|[G|[G|[G|[G|G]]]]]]]].
 1-5: destruct G as (i & I & G);unfold lin3yb1_kind.row_miss,lin3yb1_kind.row_edge,lin3yb1_kind.row_high2,lin3yb1_kind.row_carry,lin3yb1_kind.row_mid2 in G;pose proof (Pd i I (proj1 G));lia.
 - destruct G as (i & I & Q & G). destruct (Eq i I) as (U & _). destruct (R i I) as ((U9 & _) & T & _). rewrite U in Q,G.
   pose proof (tight_low k i ltac:(lia) _ _ T) as H. destruct (lin3yb1_date.split_date (f i) U9) as (E & _). unfold lin3e565_seed.thirdDate in E. replace (f i-1) with (8+4*third (f i)+lin3yb1_date.sl (f i)) in H by lia. lia.
 - unfold lin3yb1_cover.GAP_two_tie in G. rewrite (proj1 (Eq 0 ltac:(lia))) in G. lia.
 - destruct G as (i & I & J & G). pose proof (Pd i I J). lia.
 - apply G. unfold lin3yb1_date.topDatesL. destruct (Eq (k-7) ltac:(lia)) as (A & _). destruct (Eq (k-6) ltac:(lia)) as (B & B'). destruct (Eq (k-5) ltac:(lia)) as (C & C').
   rewrite A,B,C. replace (k-6) with (S (k-7)) in B' by lia. replace (k-5) with (S (k-6)) in C' by lia. rewrite T7 in B'. rewrite T6 in C'.
   replace (S (k-7)) with (k-6) in B' by lia. replace (S (k-6)) with (k-5) in C' by lia. rewrite B',C'.
   assert (D8:lM k m (k-7)=838).
   { destruct (R (k-7) ltac:(lia)) as (V & _ & [H|(_ & H)]);[|lia]. rewrite (proj2 (Eq (k-7) ltac:(lia))). lia. }
   rewrite D8. repeat split;try assumption;reflexivity.
Qed.
(* THE CHECK on integers *)
Local Open Scope Z_scope.
Definition rowTest (k:nat) (X:Z) (e:lin3w48_fast.ent) (u d:Z) : bool :=
 (9<=?u) &&& (u<=?d) &&& lin3ex6u_fast.tightE e (u-1) (5+2*idx u) X &&& (if u=?d then true else lin3ex6u_fast.highLE e u (u/2) X &&& (32*Z.of_nat k+1609<=?u)).
Definition datesT (k:nat) (mZ:Z) (L:list Z) : bool :=
 let X:=lin3w48_c_y01g_num.scaleZ k in let tb:=lin3w48_fast.table k X (k-4) in let g:=lin3w48_fast.getE k X tb in let f:=fun i=>List.nth i L 0 in
 allZ (fun i=>rowTest k X (g i) (f i) (match i with O => mZ+1 | S j => idx (f j) end)) (List.seq 0 (k-4)) &&& (0<=?mZ) &&& (f 0%nat<?mZ) &&& (f (k-7)%nat=?838) &&& (f (k-6)%nat=?207) &&& (f (k-5)%nat=?49).
Lemma idx_third u : 9<=u -> Z.of_nat (third (Z.to_nat u))=idx u.
Proof. intro H. unfold lin3e565_tail.thirdLength,idx. rewrite Nat2Z.inj_div,Nat2Z.inj_sub,Z2Nat.id by lia. reflexivity. Qed.
Lemma row_num k i u d : (7<=k)%nat -> rowTest k (lin3w48_c_y01g_num.scaleZ k) (lin3w48_fast.direct k (lin3w48_c_y01g_num.scaleZ k) i) u d=true -> numRow k i (Z.to_nat u) (Z.to_nat d).
Proof.
 intros K T. unfold rowTest in T. repeat rewrite lazy_and in T. destruct T as (((A & B) & C) & D). apply Z.leb_le in A,B. pose proof (lin3w48_c_y01g_num.scale_ok k) as Sc.
 pose proof (idx_third u A) as Ix. pose proof (Z.div_mod (u-9) 4 ltac:(discriminate)) as E. pose proof (Z.mod_pos_bound (u-9) 4 eq_refl) as F. fold (idx u) in E.
 split;[lia|]. split.
 - rewrite lin3ex6u_fast.tight_l,lin3w48_c_y01g_fast.tight_eq in C. apply (lin3w48_c_x21_safe.tight_testL k i (Z.to_nat u-1) (5+2*third (Z.to_nat u)) _ _ _ K Sc) in C;[exact C|lia|lia|lia].
 - destruct (u=?d) eqn:Ed;[left;apply Z.eqb_eq in Ed;subst;reflexivity|right]. rewrite lazy_and in D. destruct D as (D & G). apply Z.leb_le in G.
   rewrite lin3ex6u_fast.high_l,lin3w48_c_y01g_fast.high_eq in D. assert (Hv:Z.of_nat (Z.to_nat u/2)=u/2) by (rewrite Nat2Z.inj_div,Z2Nat.id by lia;reflexivity).
   split;[|lia]. apply (lin3w48_c_x12_line.high_testL k i (Z.to_nat u) (Z.to_nat u/2) _ _ _ K Sc) in D;[exact D|lia|exact Hv|]. apply Nat.Div0.div_le_upper_bound. lia.
Qed.
Theorem dates_sound k L : (9<=k)%nat -> datesT k (Z.of_nat (lin3yb1_own.rootM k)) L=true -> ~lin3yb1_line.ownGap k.
Proof.
 intros K T. unfold datesT in T. cbv zeta in T. repeat rewrite lazy_and in T. destruct T as (((((A & _) & B) & T7) & T6) & T5). apply Z.ltb_lt in B. apply Z.eqb_eq in T7,T6,T5.
 pose proof (all_seq _ _ _ A) as Al. clear A. apply (nums_out k (fun i=>Z.to_nat (List.nth i L 0)) K). split.
 - intros i I. specialize (Al i ltac:(lia)). cbv beta in Al. rewrite lin3w48_fast.get_eq in Al. pose proof (row_num k i _ _ ltac:(lia) Al) as R.
   destruct i as [|j]. + replace (Z.to_nat (Z.of_nat (lin3yb1_own.rootM k)+1)) with (S (lin3yb1_own.rootM k)) in R by lia. exact R.
   + assert (A9:9<=List.nth j L 0) .
     { pose proof (proj1 (proj1 R)) as H. pose proof (proj2 (proj1 R)) as H'. pose proof (Z2Nat.id (idx (List.nth j L 0))) as Z1. unfold idx in *. destruct (Z_lt_ge_dec (List.nth j L 0) 9) as [N|N];[|lia].
       assert ((List.nth j L 0-9)/4<0) by (apply Z.div_lt_upper_bound;lia). lia. }
     rewrite <-(idx_third _ A9),Nat2Z.id in R. exact R.
 - rewrite T7,T6,T5. repeat split;try reflexivity. destruct (Z_lt_ge_dec (List.nth 0 L 0) 0) as [N|N].
   + specialize (Al 0%nat ltac:(lia)). cbv beta in Al. rewrite lin3w48_fast.get_eq in Al. pose proof (row_num k 0 _ _ ltac:(lia) Al) as ((R & _) & _). lia.
   + lia.
Qed.
Local Close Scope Z_scope.
(* the root of a record *)
Theorem pays_out k : lin3yb1_root.rootPays k -> ~lin3yb1_root.rootGap k.
Proof.
 intro Py. intros [G|[G|[G|[G|G]]]].
 - destruct G as (_ & N & _). exact (N Py).
 - destruct G as (_ & N & _). exact (N Py).
 - destruct G as (E & (_ & T) & _). unfold lin3yb1_root.rootPays,lin3h68_root.rootFirstL in Py. cbv zeta in Py. destruct Py as [Py|(O & _)];[|lia].
   unfold lin3yb1_root.rootX in T. unfold lin3e570_row.rowPrice in Py. unfold lin3e573_order.valueAt,lin3e259_index.markerAt in T.
   replace (2-2+(lin3yb1_own.rootC k+1)/2) with (lin3yb1_own.rootC k/2) in T; [|pose proof (Nat.div_mod_eq (lin3yb1_own.rootC k) 2);symmetry;cbn [Nat.sub Nat.add];symmetry;apply Nat.div_unique with 1;lia].
   change (lin3e41_tow.dP (lin3e257_measured.lowD k 3)) with (lin3e223_place.upperP k) in Py. lia.
 - destruct G as (_ & N & _). exact (N Py).
 - destruct G as (_ & N & _). exact (N Py).
Qed.
Theorem out_of_gaps N r m L : 9<=level N -> lR r=Ordinary -> lin3xg2_level.rootFact N r m -> datesT (level N) (Z.of_nat m) L=true ->
 ~lin3yb1_root.rootGap (level N) /\ ~lin3yb1_line.rowsGapL (level N).
Proof.
 intros K O RF T. destruct (lin3yb1_line.record_own N r m K RF) as (Em & Et). split.
 - apply pays_out. unfold lin3xg2_level.rootFact in RF. rewrite O in RF. destruct RF as (T3 & (_ & _ & Py & _)). unfold lin3yb1_root.rootPays.
   rewrite (lin3yb1_own.own_eq N (level N-7) ltac:(lia) K),<-Em,<-Et. replace (4*m+12+lT r) with (lin3x03_mid.cutDate m (lT r)) by (unfold lin3x03_mid.cutDate;lia). exact Py.
 - intros (_ & G). subst m. exact (dates_sound _ L K T G).
Qed.
