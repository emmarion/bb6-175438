(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e89_to_e701_range e206_to_e618_low e235_to_x75_room e38_to_e239_charge d0_to_e18_cycle e20_to_xh4_ser e221_to_e308_gate
 e225_to_e226_exit e270_to_e615_leaf e318_to_i23_rows e415_to_e415_join e445_to_i49_final e494_to_h10_route e623_to_w03_size e726_to_xu2_inst
 e768_to_ya5_kstop e83_to_e105_model exv_to_zg_exit e121_to_e202_path c5_to_f84_kind.
From L3 Require lin3f40_gap lin3e93_sweep lin3e221_loop lin3e35_kap lin3h94_tail lin3xt6_route.
Unset Lia Cache. Unset Nia Cache.

Module lin3v17_lsize.
Import lin3e221_loop lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Opaque upperP.
(* At the top row the remaining gap is the initial gap less one per row. *)
Lemma top_heights n :
 let k:=level n in let T:=lin3e38_lvl.PL k (2+n) in
 let e:=lin3e226_space.exitSize n in
 4*lin3i25_sizes.farE k e n+22*P0K k+38=4*T+4*n /\
 4*lin3i25_sizes.farX k e n+22*P0K k+22=8*T+4*n.
Proof.
 intros k T e.
 pose proof (lin3i25_sizes.exit_gap n) as Gap. pose proof (lin3i25_sizes.exit_ten n) as H.
 fold e k in Gap,H. pose proof (lin3i25_sizes.farE_balance k e n ltac:(lia)) as B.
 change (lin3e38_lvl.PL k (2+n)) with T in B.
 lia.
Qed.
(* The window for the size of the suffix in front of a line. It ends sixteen
   below the exit and starts one P0K below the size of the last row. *)
Definition lineWin n v : Prop :=
 let k:=level n in let T:=lin3e38_lvl.PL k (2+n) in
 T+n+16<=v+P0K k /\ 2*v+11*P0K k+43<=4*T+2*n.
End lin3v17_lsize.

Module lin3v17_lopen.
(* A returning line needs only the kind and a height in this interval. *)
Import lin3e20_zone lin3e221_loop lin3i25_sizes lin3v17_lsize.
Local Open Scope nat_scope.
(* The same inequalities ensure that a line can pay, and bound every
   suffix of its last contact. *)
Lemma line_bounds n v : let k:=level n in lineWin n v ->
 let T:=lin3e38_lvl.PL k (2+n) in let f:=farX k (lin3e226_space.exitSize n) n in let e:=2+v+f in
 10<=v /\ v+16<=f<=2*v /\ 2*T+9<=e /\ e+5<=Pnx T /\
 forall p,Pnx T+e<=p<=Pnx T+e+4 -> lin3f49_tail.tailWidth n p.
Proof.
 intros k Win. assert (K:k=n+4) by (unfold k,level;lia). unfold lineWin in Win. cbv zeta in Win. fold k in Win.
 destruct (lin3v05_band.level_prices k n K) as (_ & HT & Hz & _).
 pose proof (top_heights n) as HF. cbv zeta in HF,HT. fold k in HF.
 unfold lin3f49_tail.tailWidth,lin3f49_tail.behindRow. fold k. set (T:=lin3e38_lvl.PL k (2+n)) in *.
 unfold Pnx in *. repeat split;intros;lia.
Qed.
End lin3v17_lopen.

Module lin3v19_floor.
Import lin3e221_loop lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDateO lastTurnO.
Definition resOf n : nat := lin3i25_sizes.farE (level n) (lin3e226_space.exitSize n) n+3.
(* The window alone puts the suffix above the reserve of the opening. *)
Lemma line_high n v : lin3v17_lsize.lineWin n v -> resOf n+21<=S v.
Proof.
 unfold lin3v17_lsize.lineWin,resOf. cbv zeta. intros (Low & _). pose proof (lin3v17_lsize.top_heights n) as H. cbv zeta in H.
 pose proof (lin3v05_band.level_prices (level n) n ltac:(unfold level;lia)) as (_ & Big & _). lia.
Qed.
(* The start of a line with n rows above the root. Behind the gap which its
   death uses up stand a frozen register, the gap G, and the short suffix
   that the child left. The child ended at height v+1. *)
Definition lineStart n (dst:Q*tape) :=
 exists G k v,lin3f40_gap.DeathGap n G (lin3h23_blank.lineTail k v) dst /\ lin3e218_space.ample (resOf n) G /\
  (Z.of_nat G<=lin3e93_sweep.p4 (v+12))%Z /\ lin3v17_lsize.lineWin n v.
End lin3v19_floor.

Module lin3xs8_stop.
(* A root passes its last turn q at the date q or q+1. Nothing here
   depends on the origin: the money of a turn is its first amount, and
   the origin only scales that amount (lin3e699_guard.first_scale). *)
Import lin3e221_loop lin3e223_place lin3e227_relay lin3e35_kap lin3e659_bound lin3e83_law lin3e787_stop lin3h05_origin lin3h94_tail lin3xs4_stop
 lin3xt6_route lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque upperP P0K wideMarker.
Section Money.
Local Open Scope Z_scope.
Local Opaque pK.
Lemma amount_at o n q : lin3e308_gate.amount (level n) (nextEight (indexO o q+8)) (twoExtra (S (S (countO o q))))=firstAmount o (level n) q.
Proof.
 unfold firstAmount. rewrite <-lin3e699_guard.meter_formulaO.
 f_equal;unfold nextEight,twoExtra,indexO,countO;lia.
Qed.
End Money.
Section Visit.
Variables (o:bool) (n q:nat).
Local Notation k := (level n).
Hypothesis K : 4<=k.
Hypothesis Late : lin3e671_law.rootDateO o k<=q.
Lemma started : first_dateO o k<=q.
Proof. pose proof (lin3h70_root.origin_age o k K) as A. lia. Qed.
Lemma short_visit : turnPaid o k (q-1)=true -> (forall c (RT:Route c o (S n)),passAt RT q) -> finalVisit o n q q.
Proof.
 intros Pay Visit.
 assert (Two:2<=q) by (pose proof (lin3h70_root.origin_age o k K);lia).
 pose proof (lin3w23_marker.kept o k (q-1) ltac:(lia) Pay) as Zero. replace (S (q-1)) with q in Zero by lia.
 split;[lia|]. split;[exact (lin3xf5_scan.low_fee _ _ _ (lin3e669_origin.table_rapid k 0 ltac:(lia)) Zero)|].
 intros c RT X Y src Turn Site. unfold turned in Turn. rewrite Nat.eqb_refl in Turn. rewrite Turn. exact (Visit c RT _ src Site).
Qed.
Hypothesis Room : 35*q+2*k+94<P0K k.
Lemma full_visit : lin3e223_cycle.fullGates k (nextEight (indexO o q+8)) (twoExtra (S (S (countO o q)))) ->
 turnPaid o k q=false -> finalVisit o n q (S q).
Proof.
 intros Full Unpaid. pose proof (lin3e700_space.turn_limit o n q Room) as Space.
 pose proof Full as (A & _ & _ & D & Wide).
 destruct (lin3e308_factor.three_amounts k _ _ ltac:(lia) (lin3e92_inv.valOKh_exp k ltac:(lia) _ _ (proj1 A))) as (_ & _ & Price).
 rewrite amount_at in Price.
 assert (No:~lin3e221_full.mergeOK k (nextEight (indexO o q+8)+6) (S (S (twoExtra (S (S (countO o q))))))).
 { intro P. apply (lin3e308_gate.merge_amount k _ _ ltac:(lia) (proj1 D)) in P. rewrite Price in P. apply Z.ltb_ge in Unpaid. lia. }
 split;[lia|]. split.
 { apply (lin3w23_marker.fee_cap o k q ltac:(lia)). apply (full_amount k _ _ ltac:(lia) (proj1 D)) in Wide. rewrite Price in Wide.
   pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). lia. }
 (* The turn q is an ordinary one. At the date q+1 the contact is refused, since the turn before it is not paid. *)
 intros c RT X Y src Turn Site.
 unfold turned in Turn. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l _)) in Turn.
 destruct (lin3i39_tail.shift_on o (S n) q [] X src) as (up & Rise & Free);[|exact Site|].
 { split;[unfold pairsO in *;lia|].
   replace (indexO o q+8*2) with (nextEight (indexO o q+8)) by (unfold nextEight;lia).
   replace (countO o q+2*2) with (twoExtra (S (S (countO o q)))) by (unfold twoExtra;lia). exact Full. }
 destruct (lin3i39_tail.shift_first o (S n) X (S q) [] up Y [] (le_S _ _ started) Free Turn) as (mid & Out & Next).
 refine (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ (progress_trans _ _ _ _ Rise Out))
  (first_pass c o (S n) (S q) RT ltac:(unfold pairsO in *;lia) _ Y mid Next)).
 intro En. apply No. refine (proj2 (proj2 (proj2 (lin3e308_test.next_paid k _ _ ltac:(lia) Full _)))).
   destruct (next_date o q) as (Ni & Nt). rewrite Ni,Nt in En. replace (nextEight (indexO o q+8)+8) with (nextEight (nextEight (indexO o q)+8)) by (unfold nextEight;lia). exact En.
Qed.
End Visit.
End lin3xs8_stop.
