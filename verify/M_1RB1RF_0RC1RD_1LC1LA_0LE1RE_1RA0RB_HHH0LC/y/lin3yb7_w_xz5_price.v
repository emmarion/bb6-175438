(* lin3yb7_w_xz5_price (stage lin3xz5): THE PRICES OF THE LINE'S ROWS, 2-adically and against the toll.  Row i of level k, i + 5 <= k, its deck has the size, factor and shift of rD k i; only its start differs (massR k i / 16336).
     date_far   : k + i + 10 <= 2^(i+1) (u - u/2) at u = lU k m i, every row, from 49 <= lU k m (k-5) alone (the premise of lin3yb7_w_xz3_adic.row_adicAt2).  The plain 2 (k + i + 10) <= u fails at the tied rows of the top (date 49 at i = k-5, k >= 10);
     date_plain : a row with 8 k + 400 <= thirdLength u has the plain one (lin3yb7_w_yb1_kindA.rowFacts says so);
     deck_far, deck_under : on ANY deck with those three, any start, any date far enough: 8 L_f < |toll - price|, so price < toll gives price + 8 L_f <= toll;  f = lin3xz4_num.fr k i = 8 (k + i) + 72;
     line_floor : lin3xx3_fit.floorOK for the line's size;
     row_under  : the same for lP k i (lU k m i), as soon as some deck has that price (hasRow);  row_underR : m = rootM k, given U 0 < m (no GAP_two_tie).   No level cap, no width, no test. *)
From L3 Require lin3xz4_num lin3yb7_w_xz0_cell lin3xy4_adic lin3xy9_top lin3xy9_clock lin3yb7_w_xy1_kind lin3yb1_date lin3yb1_own lin3yb1_rect lin3xx3_fit lin3xx0_root lin3xu0_row lin3b1_jump lin3e17_law lin3h78_wide lin3e38_lvl lin3e35_kap lin3e83_law lin3e573_order lin3e570_row lin3e227_upper lin3e39_inst lin3ex5_tie lin3e221_loop lin3e565_tail lin3ex6_open lin3h17_e546_gate lin3i43_rows lin3xg2_rows.
From Coq Require Import Arith ZArith NArith Lia.
From L3 Require Import lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation lU := lin3yb1_date.lU.
Local Notation lP := lin3yb1_date.lP.
Local Notation lX := lin3yb1_date.lX.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation fr := lin3xz4_num.fr.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Definition farAt (k i u:nat) : Prop := (Z.of_nat k+Z.of_nat i+10<=2^Z.of_nat (S i)*Z.of_nat (u-u/2))%Z.
Theorem date_far k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> farAt k i (lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. set (u:=lU k m i) in *. unfold farAt.
 assert (D1:23*4^(k-5-i)<=u-u/2) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));pose proof (Nat.div_mod_eq u 2);lia).
 set (a:=k-5-i) in *.
 assert (G:(Z.of_nat k+Z.of_nat i+10<=2^Z.of_nat (S i)*(23*Z.of_nat (4^a)))%Z).
 { assert (E1:(Z.of_nat i+1<=2^Z.of_nat i)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat i) ltac:(lia) ltac:(lia));lia).
   assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+i) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (E4:(2^Z.of_nat i*1<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (Tj:(0<=2^Z.of_nat (S i))%Z) by (apply Z.pow_nonneg;lia). eapply Z.le_trans;[exact G|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem date_plain k i u : i<=k -> 8*k+400<=lin3e565_tail.thirdLength u -> 2*(k+i+10)<=u.
Proof. intros I H. unfold lin3e565_tail.thirdLength in H. pose proof (Nat.div_mod_eq (u-9) 4). lia. Qed.
Lemma plain_far k i u : 2*(k+i+10)<=u -> farAt k i u.
Proof.
 intro H. unfold farAt. pose proof (Nat.div_mod_eq u 2). assert (T:(1<=2^Z.of_nat (S i))%Z) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S i)) ltac:(lia) ltac:(lia));lia).
 assert (A:(1*Z.of_nat (u-u/2)<=2^Z.of_nat (S i)*Z.of_nat (u-u/2))%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Theorem line_floor k i : 7<=k -> i+5<=k -> lin3xx3_fit.floorOK (lSz k i) (fr k i).
Proof. intros K I. pose proof (lin3xz4_num.row_floor k i K I) as H. rewrite (lin3xu0_row.row_size k i K ltac:(lia)) in H. exact H. Qed.
Section Deck.
Variables (k i:nat) (d:ldat) (r:Z) (u:nat).
Hypothesis K : 7<=k.
Hypothesis I : i+5<=k.
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S i)).
Hypothesis Far : farAt k i u.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation a0 := (Z.of_nat k+Z.of_nat i+10)%Z.
Local Notation Ww := (lin3xy4_adic.Wd k (S i)).
Theorem deck_far : (8*Z.of_N (LpN (fr k i))<Z.abs (tollL P-y))%Z.
Proof.
 pose proof (lin3xy4_adic.wd_cone k K (S i)) as C. rewrite <-Ep in C. destruct C as ((w & W0 & Ew) & W1 & W2 & P0).
 pose proof (lin3xz4_num.room_pk k i K I) as R. pose proof (lin3xz4_num.row_big k i K I) as RB. rewrite (lin3xu0_row.row_size k i K ltac:(lia)),<-Ep in RB.
 assert (Dy:(2^(16*a0) | y-lin3e39_inst.cT k (S i))%Z).
 { pose proof (Nat.Div0.mul_div_le u 2) as H2. unfold farAt in Far. refine (lin3yb7_w_xz0_cell.row_adic k i d r u (u/2) a0 (16*a0) K Ld El Ek _ _ R _);lia. }
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia)) as Fx0.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 specialize (Fx0 ltac:(lia) (S i)).
 pose proof (lin3h78_wide.toll_form (lin3e38_lvl.PL k (S (S i))) (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as T. rewrite <-Ep in T.
 assert (Vx:(2^(16*a0) | 4^Z.of_nat P)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 set (z:=(3*(tollL P-y)-(Ww-9*Z.of_nat P-20))%Z).
 assert (Dz:(2^(16*a0) | z)%Z).
 { replace z with (32*4^Z.of_nat P-3*(y-lin3e39_inst.cT k (S i))-(3*lin3e39_inst.cT k (S i)+Ww))%Z by (unfold z;lia).
   apply Z.divide_sub_r;[apply Z.divide_sub_r;[apply Z.divide_mul_r,Vx|apply Z.divide_mul_r,Dy]|exact Fx0]. }
 assert (Nz:z<>0%Z) by (unfold z;lia).
 pose proof (lin3xz4_num.div_gap (2^(16*a0)) z ltac:(apply Z.pow_pos_nonneg;lia) Dz Nz) as G.
 pose proof (lin3e17_law.LpN_Z (fr k i)) as Lh. rewrite lin3xx0_root.pow4_two in Lh by lia.
 pose proof (lin3xy4_adic.size_top k (S (S i)) ltac:(lia)) as Tp. rewrite <-Ep in Tp. set (p:=Z.of_nat P) in *.
 set (e:=(Z.of_nat k+Z.of_nat i)%Z) in *.
 assert (E1:(2^(16*(e+10))=2^14*2^(16*e+146))%Z) by (rewrite <-Z.pow_add_r by lia;f_equal;unfold e;lia).
 assert (E2:(2^(2*Z.of_nat (S (fr k i)))=2^(16*e+146))%Z) by (f_equal;unfold e,lin3xz4_num.fr;lia).
 assert (P2:(p*p<=2^(16*e+146))%Z).
 { transitivity (2^(2*(Z.of_nat k+Z.of_nat (S (S i)))+4)*2^(2*(Z.of_nat k+Z.of_nat (S (S i)))+4))%Z;[apply Z.mul_le_mono_nonneg;lia|].
   rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold e;lia. }
 rewrite E1 in G. rewrite E2 in Lh. change (2^14)%Z with 16384%Z in G. unfold z in G. revert G Lh P2 W1 W2 P0. generalize (2^(16*e+146))%Z (p*p)%Z. clear. intros. lia.
Qed.
Corollary deck_under : (y<tollL P)%Z -> (y+8*Z.of_N (LpN (fr k i))<=tollL P)%Z.
Proof. intro L. pose proof deck_far. lia. Qed.
End Deck.
(* THE NUMBER lP: it is the price of a row *)
Definition hasRow (k i:nat) : Prop := exists d r,LvD d /\ dlam d=lin3e39_inst.lamT (S i) /\ dkap d=lin3e39_inst.kapT k (S i) /\ dP d=lin3e38_lvl.PL k (S (S i)) /\ forall u a,a<=u -> valueAt d r u a=lX k i u a.
Theorem row_under k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> hasRow k i -> (lP k i (lU k m i)<tollL (lSz k i))%Z -> (lP k i (lU k m i)+8*Z.of_N (LpN (fr k i))<=tollL (lSz k i))%Z.
Proof.
 intros K I T (d & r & Ld & El & Ek & Ep & V) H. pose proof (deck_under k i d r (lU k m i) K I Ld El Ek Ep (date_far k m i K I T)) as G.
 assert (E:rowPrice d r (lU k m i)=lP k i (lU k m i)) by (apply V;apply Nat.Div0.div_le_upper_bound;lia). rewrite E,Ep in G. exact (G H).
Qed.
Section Line.
Variables (n m:nat).
Local Notation ka := (lin3e221_loop.level n).
Hypothesis K : 9<=ka<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : lU ka m 0<m.
Theorem has_line i : i+5<=ka -> hasRow ka i.
Proof.
 intro I. assert (CM:0<ka-6) by lia. assert (K7:7<=ka) by lia. destruct i as [|j].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). pose proof (lin3yb7_w_xy1_kind.Two n m 0 K Lim Tp NT CM) as R.
   eexists _,_. split;[exact (proj1 R)|]. split;[exact El|]. split;[exact Ek|]. split;[exact Ep|]. exact (lin3yb7_w_xy1_kind.val_two n m 0 K Lim Tp NT CM).
 - destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). pose proof (lin3yb7_w_xy1_kind.Rect n m 0 K Lf Lim Tp NT CM j ltac:(lia)) as R.
   eexists _,_. split;[exact (proj1 R)|]. split;[exact El|]. split;[exact Ek|]. split;[exact Ep|]. intros u a. exact (lin3yb7_w_xy1_kind.val_row n m 0 K Lf Lim Tp NT CM j u a ltac:(lia)).
Qed.
End Line.
(* AT THE ROOT'S OWN LAST CALL, line levels *)
Theorem row_underR N i : let k:=lin3e221_loop.level N in 9<=k -> k mod 4=1 -> lU k (rootM k) 0<rootM k -> i+5<=k ->
 (lP k i (lU k (rootM k) i)<tollL (lSz k i))%Z -> (lP k i (lU k (rootM k) i)+8*Z.of_N (LpN (fr k i))<=tollL (lSz k i))%Z.
Proof.
 intros k K K41 NT I. pose proof (lin3xy9_top.top_line k K) as Tp.
 assert (Kz:exists z,k=z+7) by (exists (k-7);lia). destruct Kz as (z & Kz).
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q).
 { intros q H. pose proof (lin3yb1_own.own_eq N z Kz K) as Eq. fold k in Eq. apply (lin3yb1_own.own_limit N z Kz K K41). fold k. lia. }
 apply (row_under k (rootM k) i ltac:(lia) I).
 - pose proof (lin3yb1_date.low_line k (rootM k) (lin3xy9_top.low_natural k ltac:(lia)) (k-5) ltac:(lia)) as A. pose proof (lin3yb1_date.Lk_low (k-5-(k-5))). lia.
 - exact (has_line N (rootM k) (conj K (le_n _)) (lin3yb1_own.own_open N K) Lim Tp NT i I).
Qed.
