(* lin3xv6_kind (stage lin3xv6, ROWS COVER): THE KIND OF ROW j AS A FUNCTION OF THE LEVEL'S OWN INTEGERS, and the exact gaps of one row.
   Row j: 0 = row two, 1 = row three, 2+i = row 4+i.  x = rU k j its date, m = rM k j its deadline, y = its price at x, X = 4^P.  No boolean test, no table, no level cap, no number width.
   next_paid : an unpaid row, at an even or an odd date, pays its toll one date later with two markers to spare (from the date's definition alone: the price has passed the ceiling)
   zero_low  : marker 0 at the last date before the deadline is saved, every row
   fact_of   : off the gaps of row j its kind is a fact in the sense of lin3xu0_state *)
From L3 Require lin3exv_dates lin3e227_upper lin3e570_row lin3e584_row lin3e647_price lin3e586_gain lin3e671_law lin3e668_law lin3e663_drift lin3e772_index lin3i23_rows lin3i43_cut lin3xi2_gone lin3exv_dates lin3xu0_row lin3xu0_walk lin3xu0_state lin3xe2_row lin3e565_tail.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Import ListNotations.
From L3 Require Import lin3xu0_state.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT tollL lin3e671_law.rootDate AP.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Definition price (k j:nat) : Z := rowPrice (rD k j) (rR k j) (rU k j).
Definition top (k j:nat) : Z := (4^Z.of_nat (dP (rD k j)))%Z.
Definition rowToll (k j:nat) : Z := tollL (dP (rD k j)).
Definition kindOf (k j:nat) : rstate := if rU k j=?rM k j then Tie else if (rowToll k j<=?price k j)%Z then Paid else
 if Nat.odd (rU k j) then Odd else if rU k j mod 4=?2 then Spent else Carry.
(* THE GAPS OF ONE ROW *)
Definition row_miss (k j:nat) : Prop := rU k j<rM k j /\ (AP (dP (rD k j))<price k j<rowToll k j)%Z.
Definition row_edge (k j:nat) : Prop := S (rU k j)=rM k j /\ (price k j<=AP (dP (rD k j)))%Z.
Definition row_high2 (k j:nat) : Prop := S (rU k j)<rM k j /\ rU k j mod 4=2 /\ (price k j<=AP (dP (rD k j)))%Z /\ (352*top k j<15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))%Z.
Definition row_high0 (k j:nat) : Prop := S (rU k j)<rM k j /\ rU k j mod 4=0 /\ (price k j<=AP (dP (rD k j)))%Z /\ (11*top k j<2*price k j)%Z.
Definition row_low (k j:nat) : Prop := rU k j<13.
Lemma tops P : 976<=P -> (24*Z.of_nat P+64<=4^Z.of_nat P)%Z.
Proof.
 intro H. replace P with (976+(P-976)) by lia. generalize (P-976). intro a. induction a as [|a IH].
 - rewrite Nat.add_0_r. change (Z.of_nat 976) with (4+972)%Z. rewrite Z.pow_add_r by lia. pose proof (Z.pow_gt_lin_r 4 972 ltac:(lia) ltac:(lia)). lia.
 - replace (Z.of_nat (976+S a)) with (1+Z.of_nat (976+a))%Z by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma past_ceiling k j : 7<=k -> j+4<=k -> rU k j<rM k j -> (top k j<=8*price k j)%Z.
Proof.
 intros K J L. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|D] & _);[lia|]. rewrite (lin3xu0_row.row_ceiling k j K) in D. unfold lin3e586_gain.ceiling in D.
 pose proof (tops _ (lin3xu0_row.row_wide k j K J)) as T. unfold top,price. set (X:=(4^Z.of_nat (dP (rD k j)))%Z) in *.
 pose proof (Z.div_mod (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). lia.
Qed.
Lemma before_ceiling k j u : 7<=k -> u<rU k j -> (4*rowPrice (rD k j) (rR k j) u<=top k j)%Z.
Proof. intros K L. destruct (lin3xu0_row.date_stop k j K) as (_ & _ & B). pose proof (B u L). pose proof (lin3xu0_row.row_money k j K). unfold top. lia. Qed.
Theorem next_paid k j d r u : 7<=k -> isRow k j d r -> 5<=u -> (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z ->
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2.
Proof.
 intros K R U V. pose proof (Nat.div_mod u 2 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as Ub. set (i:=u/2) in *.
 assert (I:2<=i) by lia. set (h:=S u/2).
 assert (Hh:(u mod 2=0 /\ h=i) \/ (u mod 2=1 /\ h=S i)).
 { destruct (u mod 2) as [|[|w]];[left|right|lia];split;try reflexivity;unfold h;symmetry;[apply (Nat.div_unique (S u) 2 i 1)|apply (Nat.div_unique (S u) 2 (S i) 0)];lia. }
 change (rowPrice d r u) with (valueAt d r u (u/2)) in V. fold i in V.
 pose proof (row_mass_at k j d r u i R ltac:(lia)) as Eu. pose proof (proj1 (kap_small k (S j) K)) as Kp. pose proof (lam_big (S j)) as L. change (2^20)%Z with 1048576%Z in L.
 pose proof (massR_pos k j ltac:(lia)) as Mp. pose proof R as (D & El & Ek & Ep & Em). rewrite Ep in V|-*.
 set (l:=lamT (S j)) in *. set (g:=(muL l^Z.of_nat (i-2)*l^Z.of_nat (i-2))%Z).
 assert (m0:(l<=muL l<=4*l)%Z) by (unfold muL;lia).
 assert (g0:(0<=g)%Z) by (unfold g;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (T:(tollL (PL k (S (S j)))<=valueAt d r (S u) (h-2))%Z).
 { rewrite <-Ep. apply (lin3i43_cut.toll_at d r (S u) (h-2) (massR k j) D);[rewrite Ep;exact (regPL k _ ltac:(lia))|rewrite El;exact (lamT_ge _)|rewrite El,Ek,Ep;exact (lin3i23_rows.all_constant k (S j) ltac:(lia))|lia|exact Em|].
   rewrite El,Ep. fold l. assert (X0:(0<4^Z.of_nat (PL k (S (S j))))%Z) by (apply Z.pow_pos_nonneg;lia).
   destruct Hh as [(M & H)|(M & H)];rewrite H.
   - assert (G:(gainAt l u i=muL l^2*(l^2*g))%Z) by (unfold gainAt,g;replace (u-i) with i by lia;replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     assert (G2:(gainAt l (S u) (i-2)=l^5*g)%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(i-2))) with (5+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) (massR k j) (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=l*l*(g*N))%Z) by (apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (Mu:(mu*mu<=16*(l*l))%Z) by nia.
     assert (W:((l-1)*X<=8*(16*(l*l)*(l*l*(g*N))))%Z).
     { apply Z.le_trans with (8*(mu*mu*(l*l*(g*N))))%Z.
       - replace (mu*mu*(l*l*(g*N)))%Z with (mu^2*(l^2*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;assumption. }
     replace (l^5*g*N)%Z with (l*(l*l*(l*l*(g*N))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (G:(gainAt l u i=muL l^2*(l^3*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (u-i)) with (3+Z.of_nat (i-2))%Z by lia;replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     assert (G2:(gainAt l (S u) (S i-2)=muL l*(l^5*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(S i-2))) with (5+Z.of_nat (i-2))%Z by lia;replace (Z.of_nat (S i-2)) with (1+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) (massR k j) (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=mu*(l*l*l*(g*N)))%Z) by (apply Z.mul_nonneg_nonneg;[lia|];apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (W:((l-1)*X<=8*(4*l*(mu*(l*l*l*(g*N)))))%Z).
     { apply Z.le_trans with (8*(mu*(mu*(l*l*l*(g*N)))))%Z.
       - replace (mu*(mu*(l*l*l*(g*N))))%Z with (mu^2*(l^3*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[exact W0|lia]. }
     replace (mu*(l^5*g)*N)%Z with (l*(l*(mu*(l*l*l*(g*N)))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 assert (Hu:h<=S u) by (unfold h;apply Nat.Div0.div_le_upper_bound;lia).
 split.
 - change (rowPrice d r (S u)) with (valueAt d r (S u) h). rewrite <-Ep. refine (Z.le_trans _ _ _ (eq_ind_r (fun p=>_ p<=_)%Z T Ep) _). apply mark_order;try lia;[exact D|]. unfold capital. rewrite Em. lia.
 - fold h. pose proof (lin3exv_dates.toll_ratio' k j K) as TR.
   destruct (lin3e663_drift.reached_bar d r (S u) (h-2) ltac:(fold h;lia) ltac:(rewrite Ep;lia)) as [_ B]. lia.
Qed.
Lemma ap_two k j : 7<=k -> j+4<=k -> (2*top k j<=AP (dP (rD k j)))%Z.
Proof. intros K J. pose proof (proj1 (lin3xi2_gone.ap_room k j _ _ K (lin3xu0_row.row_is k j K J))) as A. unfold top. pose proof (Z.pow_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia)). lia. Qed.
Theorem zero_low k j : 7<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=rU k i) -> (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Proof.
 intros K J Cb H. pose proof (ap_two k j K J) as A. refine (Z.le_trans _ _ _ _ A). unfold top. pose proof (lin3xu0_row.row_is k j K J) as R. destruct j as [|i].
 - change (rM k 0) with (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))). replace (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))-1) with (lin3e668_law.finalCall (lin3e671_law.rootDate k)) by lia.
   exact (lin3exv_dates.ordinary_root k _ _ K R ltac:(lia)).
 - specialize (H i eq_refl). change (rM k (S i)) with (lin3e565_tail.thirdLength (rU k i)). replace (rU k i) with (S (rU k i-1)) by lia.
   refine (lin3exv_dates.ordinary_row k i _ _ _ _ (rU k i-1) K (lin3xu0_row.row_is k i K ltac:(lia)) R ltac:(lia) _). exact (before_ceiling k i (rU k i-1) K ltac:(lia)).
Qed.
Theorem fact_of k j : 7<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 row_low k j \/ row_miss k j \/ row_edge k j \/ row_high2 k j \/ row_high0 k j \/ (13<=rU k j /\ Fact k j (kindOf k j)).
Proof.
 intros K J Cb H. pose proof (zero_low k j K J Cb H) as Z0. unfold row_low,row_miss,row_edge,row_high2,row_high0.
 destruct (lin3xu0_row.date_stop k j K) as (Le & _ & _).
 destruct (Nat.lt_ge_cases (rU k j) 13) as [?|G13];[tauto|]. unfold kindOf.
 destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[do 5 right;split;[exact G13|exact E]|]. assert (Lt:rU k j<rM k j) by lia.
 destruct (Z.leb_spec (rowToll k j) (price k j)) as [T|T];[do 5 right;split;[exact G13|exact (conj Lt T)]|].
 destruct (Z_lt_ge_dec (AP (dP (rD k j))) (price k j)) as [A|A];[tauto|]. assert (Cap:(price k j<=AP (dP (rD k j)))%Z) by lia.
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[tauto|]. assert (Jm:S (rU k j)<rM k j) by lia.
 pose proof (past_ceiling k j K J Lt) as V. destruct (next_paid k j _ _ (rU k j) K (lin3xu0_row.row_is k j K J) ltac:(lia) V) as (Pd & Ma).
 assert (Mb:0<wideMarker (rD k j) (rR k j) (rM k j-1)) by (exact (saved_pos k j (rM k j-1) K J ltac:(lia) Z0)).
 destruct (Nat.odd (rU k j)) eqn:O.
 - assert (Od:rU k j mod 2=1) by (apply Nat.odd_spec in O;destruct O as (a & Ea);symmetry;apply (Nat.mod_unique _ 2 a 1);lia).
   do 5 right. split;[exact G13|]. split;[exact (lin3ya2_lean.row_ready k j K J ltac:(lia) Lt)|]. exact (conj Od (conj Jm (conj Cap (conj T (conj Pd (conj Ma Mb)))))).
 - assert (Ev:rU k j mod 2=0) by (rewrite <-Nat.negb_even in O;apply Bool.negb_false_iff in O;apply Nat.even_spec in O;destruct O as (a & Ea);symmetry;apply (Nat.mod_unique _ 2 a 0);lia).
   assert (Er:lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j)) by exact (conj Ev (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) G13) (conj Cap (conj T (conj Pd (conj Ma Mb))))))).
   destruct (Nat.eqb_spec (rU k j mod 4) 2) as [M|M].
   + destruct (Z_lt_ge_dec (352*top k j) (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))) as [B|B];[tauto|].
     do 5 right. split;[exact G13|]. assert (Ch:(15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=352*4^Z.of_nat (dP (rD k j)))%Z) by (unfold top,price in B;lia).
     exact (conj Er (conj M Ch)).
   + assert (M0:rU k j mod 4=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 4 ltac:(lia));lia).
     destruct (Z_lt_ge_dec (11*top k j) (2*price k j)) as [B|B];[tauto|]. do 5 right. split;[exact G13|].
     pose proof (tops _ (lin3xu0_row.row_wide k j K J)) as T4. unfold top,price in B.
     assert (C5:(2*rowPrice (rD k j) (rR k j) (rU k j)<=11*4^Z.of_nat (dP (rD k j)))%Z) by lia. refine (conj Er (conj M0 (conj C5 _))). unfold lin3e772_index.chargeAt. lia.
Qed.
