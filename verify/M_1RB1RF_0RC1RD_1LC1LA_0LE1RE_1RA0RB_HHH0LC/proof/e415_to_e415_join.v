(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e270_land_to_land e38_to_e239_charge d0_to_e18_cycle e121_to_e202_path e137_to_e293_walk e197_to_e356_size e206_to_e618_low
 e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e39_to_w48_pow e445_to_i49_final e494_to_h10_route e495_to_e498_short e53_to_e231_rear e595_to_e595_mass e89_to_e701_range.
From L3 Require lin3e221_loop lin3e233_train lin3e27_geo lin3e35_kap lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6u_c_h50_bridge.
Import lin3e583_lift lin3e573_order lin3e93_sweep lin3e41_tow lin3e525_tick lin3e27_geo lin3e587_inside lin3e229_hit lin3e526_child lin3e583_four
 lin3e583_block lin3e570_row lin3e570_slots lin3e566_core lin3e271_full lin3e391_narrow lin3e570_block.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Bridge.
Variable e : ldat.
Variables W r : Z.
Variable U : nat.
Hypothesis R : lin3x17_row.rowPrefix e W r U.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Lemma base_mass : vL l kp r=W.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 R))))). Qed.
Lemma rect_capital : 0<=capital e r.
Proof. unfold capital. rewrite base_mass. exact (proj1 (proj2 (proj2 R))). Qed.
(* The marker tests do not depend on the length of the prefix. *)
Theorem fund_through m : rowPrice e r m<=dM e -> lin3x17_row.rowPrefix e W r m.
Proof.
 intro Pm. pose proof R as (D & Reg & B & [Min _] & T).
 exact (conj D (conj Reg (conj B (conj (conj Min Pm) T)))).
Qed.
Theorem rect_fund u : (u<=U)%nat -> rowFund e r u.
Proof.
 intro H. pose proof R as (D & Reg & _ & Range & _ & Test).
 refine (fund_inside e r U u D rect_capital Range H _).
 intros j J v B. pose proof (Nat.Div0.mul_div_le u 2).
 exact (proj2 (Test u j ltac:(lia) B)).
Qed.
Theorem rect_pair i : (S (S i)<=U)%nat ->
 let x:=rowPrice e r (S (S i)) in let g:=train_cost P (rowPrice e r i) (rowPrice e r (S i)) in
 route P x g /\ 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2).
Proof.
 intros Bound x g. pose proof (proj1 (proj2 R)) as Reg.
 pose proof (rect_fund i ltac:(lia)) as F. pose proof (rect_fund (S i) ltac:(lia)) as G.
 destruct (price_bounds _ _ _ G) as [A C].
 pose proof (row_order e r i (S (S i)) (proj1 R) rect_capital ltac:(lia)) as Order.
 pose proof (narrow_value e _ _ _ (proj1 R) Reg (conj (proj1 (price_bounds _ _ _ F)) Order) A C
   (proj2 (price_bounds _ _ _ (rect_fund (S (S i)) Bound)))) as [B0 B1].
 split;[split;[exact B0|]|exact B1]. rewrite p4_eq in B1. fold x g in B0,B1 |- *. lia.
Qed.
Theorem rect_hit n : (n+3<=U)%nat ->
 fourFund e r n /\ 4*hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n))<=p4 (2*S P+2).
Proof.
 intro H. pose proof (rect_pair (S n) ltac:(lia)) as [L T].
 unfold fourFund. replace (n+3)%nat with (S (S (S n))) by lia.
 split;[split;[|exact L]|exact T]. intros i I. apply rect_fund;lia.
Qed.
Theorem rect_paid h : (8+4*h<=U)%nat -> routePaid e r h.
Proof.
 intro H. exact (four_calls _ _ _ (proj1 (proj2 R)) (proj1 (rect_hit (localDate h) ltac:(unfold localDate;lia)))).
Qed.
Theorem rect_bill : (4<=U)%nat -> initialBill e r.
Proof. exact (rect_hit 1). Qed.
Lemma rect_last : (9<=U)%nat -> lastPrices e r.
Proof.
 intro H. split;[exact (proj1 (rect_hit 3 ltac:(lia)))|].
 intros i Hi. apply rect_fund;lia.
Qed.
End Bridge.
Theorem rect_lone e W r U : lin3x17_row.rowPrefix e W r U -> budgeted e r [].
Proof. intro R. exact (rect_fund e W r U R 0 ltac:(lia)). Qed.
End lin3ex6u_c_h50_bridge.

Module lin3root_row.
Import lin3e636_base lin3e223_place lin3e525_relay.
Import lin3e368_origin lin3h05_origin lin3h15_e504_hist lin3e255_tick lin3e570_row lin3h17_e546_gate.
(* The balances of the root are the values of an ordinary row, from the
   opening on. *)
Section R.
Variables (o:bool) (k:nat).
Hypothesis K : 3<=k.
Local Notation d := (root k).
Local Notation r := (before o k).
Local Notation now := (atDateO o k).
Lemma clock q : rowIn d r q=now q.
Proof.
 induction q as [|q IH].
 - unfold atDateO,indexO,countO. rewrite !Nat.add_0_r. reflexivity.
 - refine (eq_trans _ (eq_sym (@due_step o k q ltac:(lia)))). change (@due o k q) with (now q). rewrite <-IH. reflexivity.
Qed.
Lemma opening_mass : startMass o k=lin3e573_order.capital d r.
Proof. reflexivity. Qed.
Lemma band : lin3e498_band.highBand k r.
Proof. unfold before. apply lin3e498_band.early_band;[lia|unfold lin3e92_inv.expOK|];destruct o;cbn [origin];lia. Qed.
End R.
(* The machine as the root sees it: it climbs, and it passes on every request
   that the word behind the rows can answer. *)
Theorem root_serves o m u : let k:=S m+2 in roomAtO o m (u-1) ->
 serves (upperP k) (rowIn (root k) (before o k)) u (freeAtO o m).
Proof.
 intros k Room. assert (K:3<=k) by (unfold k;lia).
 assert (Soon:forall j,j<u -> roomAtO o m j) by (intros j J;exact (lin3e614_run.earlier_roomO o m j (u-1) ltac:(lia) Room)).
 split.
 - intros R j z c w J Start Up. rewrite clock in Up by exact K. exact (free_stepO o m R j z w c (Soon j J) Start Up).
 - intros R D Ans j z J next c Ask Free. rewrite clock in Ask by exact K.
   exact (lin3e526_join.visit_exit o m j z R c _ next _ (Soon j J) (Ask R) Free Ans).
Qed.
End lin3root_row.

Module lin3h53_stack.
Import lin3e41_tow lin3e636_base lin3e636_ports.
Local Open Scope nat_scope.
(* A saved row adds one condition to the visit of its caller.
   The return starts with exactly the resulting visit. *)
Fixpoint layersAt (D:nat->ldat) (R:nat->Z) i a (A:visitState) : visitState :=
 match a with
 | 0 => A
 | S l => layersAt D R (S i) l (overV A (D i) (R i))
 end.

End lin3h53_stack.

Module lin3i25_sizes.
Import lin3e20_zone lin3e35_kap lin3e223_place lin3e233_train lin3e242_limit.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
(* Row 0 is the first row above the root, so row j has size PL k (2+j).
   A walk from height e above it exits at farX. *)
Local Notation rowP k j := (lin3e38_lvl.PL k (2+j)).
Definition exitOf (k J E:nat) : nat := 3+z3 (S (rowP k J)) (E-2).
Definition touchOf (k J E:nat) : nat := finalSize (PEof (rowP k J)) (E-1).
Fixpoint farE (k e J:nat) : nat :=
 match J with 0 => e | S i => touchOf k i (exitOf k i (farE k e i)) end.
Definition farX (k e J:nat) : nat := exitOf k J (farE k e J).
Lemma row_floor k J : Pnx (upperP k)<=rowP k J.
Proof.
 induction J as [|J IH];[apply le_n|].
 change (rowP k (S J)) with (Pnx (rowP k J)). unfold Pnx in *. lia.
Qed.
(* Heights alternate between entry and exit. A whole row adds
   one more to the height than to the price. *)
Lemma farE_balance k e J : 2<=e ->
 e<=farE k e J /\ farE k e J+Pnx (upperP k)=e+rowP k J+J /\
 farX k e J=farE k e J+rowP k J+4 /\ farE k e (S J)=farE k e J+3*rowP k J+9.
Proof.
 intro H. induction J as [|J IH].
 - unfold farX. cbn [farE]. unfold touchOf,exitOf,finalSize,z3,PEof.
   change (rowP k 0) with (Pnx (upperP k)). lia.
 - change (farE k e (S (S J))) with (touchOf k (S J) (exitOf k (S J) (farE k e (S J)))).
   unfold farX,touchOf,exitOf,finalSize,z3,PEof.
   change (rowP k (S J)) with (Pnx (rowP k J)). unfold Pnx in *. lia.
Qed.
Theorem exit_gap n :
 4*exitSize n+22*P0K (level n)+38=4*Pnx (upperP (level n)).
Proof.
 destruct (lin3e217_train.older_sizes n) as (_ & D).
 destruct (lin3e201_apply.sizes n) as (_ & W & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,
   lin3e221_loop.level,lin3e223_place.upperP,Pnx,lin3e218_return.depth,PK,lin3e197_dash.wide in *.
 cbv zeta in D. lia.
Qed.
Lemma exit_ten n : 10<=exitSize n.
Proof.
 destruct (lin3e226_space.exit_scale n) as (A & _ & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit. lia.
Qed.
End lin3i25_sizes.

Module lin3i37_row.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rowPrefix := lin3x17_row.rowPrefix.
Theorem rect_viable e W r U : rowPrefix e W r U -> viable e r.
Proof.
 intro R. pose proof R as (D & RA & _ & [Lo _] & _).
 exact (conj D (conj (proj1 RA) (conj (lin3ex6u_c_h50_bridge.rect_capital _ _ _ _ R) Lo))).
Qed.
End lin3i37_row.
