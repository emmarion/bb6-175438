(* A visit leaves the rows: the register that goes out, and the way back through all rows. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent machine_rules merge_fee register_state row_ascent row_gaps size_costs sweep_tape.
From L3 Require Import pair_start child_enter level_wake merge_token row_table row_visit size_regular size_row visit_step.
Import ListNotations.
Import merge_fee row_visit row_table row_gaps row_ascent sweep_tape machine_rules child_enter merge_token visit_step size_row register_state
 row_ascent.
Local Open Scope nat_scope.
Definition finalSize q p := 2+(p+q).
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* An upward walk from balance r reaches a stop, where Hold is true. Once v is paid there, the head goes back over all that the walk has put on
   the left and leaves the rows (next v). *)
Definition leads P r z Rt (Hold:side->Q*tape->Prop) (next:nat->list lev) :=
 forall X l c, brings P r X l (tapeZ P z Rt) c ->
 exists dst l', c -[tm]->* dst /\ Hold l' dst /\
 forall v R, ready l' ([S0]^^v *> R) -[tm]->* ready l ([S0]^^(N.to_nat (X-2)) *> tapeZ P (next v) R).
(* A visit beyond the rows is a request. It says how the register stops there, for every word behind the
   rows, and which tape it leaves for every amount v that may come back. *)
Definition exits P r z (Stop:side->side->Q*tape->Prop) next :=
 forall Rt, leads P r z Rt (fun l=>Stop l Rt) next.
(* The row s over the child t passes the register on, from r to the child's amount x. What the visit leaves of the child stands behind its new gaps. *)
Definition carries P r s x t (B:list lev->list lev) := exists gs,
 (forall R,passesTo P r (tapeZ P s R) gs (Pnx P) x (tapeZ (Pnx P) t R)) /\ forall w R,tapeZ P (B w) R=trailR gs (tapeZ (Pnx P) w R).
Theorem ready_carries P a b m g gf t : readyRow P a b m g gf ->
 carries P (b 0) (rowWith P (map a (seq 0 m)) (sixGap P,Some g,Some gf)::t) (further P (b m) g gf) t
  (fun w=>rowWith P (map b (seq 0 m)) (returnGap P (b m) g,None,None)::w).
Proof. intro Row. eexists. split;[intro R;exact (ready_child P a b m g gf (tapeZ (Pnx P) t R) Row)|reflexivity]. Qed.
(* So the turn of the child is the turn of its parent, and the parent passes on every request of its child. *)
Theorem parent_turn {P r s x t B R w T} :
 carries P r s x t B -> turnsTo (Pnx P) x (tapeZ (Pnx P) t R) (tapeZ (Pnx P) w T) -> turnsTo P r (tapeZ P s R) (tapeZ P (B w) T).
Proof. intros (gs & Pass & Back). rewrite Back. exact (passes_turn (Pass R)). Qed.
Theorem carry_exit {P r s x t B Stop next} :
 carries P r s x t B -> exits (Pnx P) x t Stop next -> exits P r s Stop (fun v=>B (next v)).
Proof.
 intros (gs & Pass & Back) Ask R X l c C. destruct (Pass R X l c C) as (Y & Bs & c1 & E & Go & C1). destruct (Ask R Y _ c1 C1) as (dst & k & Run & End & Ret).
 exists dst,k. split;[exact (evstep_trans _ _ _ _ Go Run)|]. split;[exact End|]. intros v T. rewrite Back.
 exact (evstep_trans _ _ _ _ (Ret v T) (labels_ready _ _ _ _ l _ (brings_two C) E)).
Qed.
(* The register of the last row stops as an odd register of size q. *)
Definition turnStop q (l r:side) c := exists I B,
 pair_start.middle q I /\ (Z.of_nat B<=8*register_size.p4 q)%Z /\ holding (firstOdd q I) B l r c.
Local Opaque merge_fee.thirdGap.
(* A child of a small value stops as an odd register there. The cells that it brings are its token without its price, and what the gap has left. *)
Lemma child_stops P x g gf l r c : let q:=S (Pnx P) in RegA P -> (0<=4*x<=p4 P)%Z ->
 (0<=4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z -> (0<=2*thirdGap P gf<p4 q)%Z ->
 brings (Pnx P) (further P x g gf) (Z.to_N (token P x g)) l r c -> turnStop q l r c.
Proof.
 intros q Reg X V Room C. pose proof (proj1 (proj1 Reg)).
 pose proof (child_middle P x g gf ltac:(lia) (proj2 V) ltac:(lia) Room) as M.
 do 2 eexists. split;[exact M|]. split;[|exact (odd_register (Pnx P) _ _ l r c C)].
 pose proof (token_floor P x g Reg ltac:(lia) ltac:(lia)) as Tk. pose proof (four_pos (Pnx P)).
 pose proof (level_wake.wide_square P q ltac:(unfold q,Pnx;lia)) as Sq. pose proof (register_size.compare_p4 (S (S (2*P+3))) q ltac:(unfold q,Pnx;lia)) as W.
 pose proof (register_size.LpN_Z (S (2*P+3))) as L1. pose proof (proj2 (proj1 (row_constants.price_limits P (proj1 Reg)))) as T.
 pose proof (OG_PE P). pose proof (size_costs.A_big _ (proj1 Reg)). pose proof (register_size.L_A P).
 unfold oddMass,further. rewrite size_costs.priceOf_gen. pose proof (size_costs.kapG_le 3 (Pnx P)) as Kp. pose proof (row_constants.p4_lin q ltac:(unfold q,Pnx;lia)) as Lin. fold q. unfold bill,token,child_behind_parent.childToken in *. set (f:=child_behind_parent.childPrice _ _) in *. clearbody f. unfold hitValue,mergeValue,PEof in *.
 set (a:=(p4 P)%Z) in *. pose proof (Z.mul_le_mono_nonneg_l (4*x) a (32*a) ltac:(lia) (proj2 X))%Z as B. replace (32*a*(4*x))%Z with (128*a*x)%Z in B by ring.
 rewrite Z.mul_add_distr_r,Z.mul_1_l in *. unfold q in *. rewrite Z2N.id by lia. set (s:=p4 (S (Pnx P))) in *. clearbody s. unfold Pnx in *. lia.
Qed.
(* A paid row whose slot holds a fee and a word sends its register over its end: the child stops there as an odd register. *)
Theorem short_exit P a b m g gf : let x:=b m in
 RegA P -> shortScan P a b m -> (4*x<=p4 P)%Z -> (p4 P<=Z.of_N g)%Z -> (3<=hitValue P x (Z.of_N g) /\ 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (22*Z.of_nat (Pnx P)+52<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 exits P (b 0) [rowWith P (map a (seq 0 m)) (sixGap P,Some g,Some gf)] (turnStop (S (Pnx P))) (fun v=>[rowWith P (map b (seq 0 m)) (N.of_nat v,None,None)]).
Proof.
 intros x Reg Scan Top Big (Lo & Hi) (V & Half) Rt X l c C. pose proof (proj1 (proj2 (proj2 Scan))) as X0. fold x in X0.
 assert (B:readyRow P a b m g gf).
 { split;[exact Scan|]. pose proof (size_costs.A_big _ (proj1 Reg)). pose proof (four_pos (2*S P+2)). unfold slotReady,price_charge_at.callable,price_charge_at.chargeAt. fold x.
   split;[lia|]. split;[exact Big|]. split;[split;[exact Lo|lia]|exact V]. }
 destruct (ready_child P a b m g gf Rt B X l c C) as (Y & Bs & c' & E & Run & Next). fold x in E,Next.
 rewrite map_app in E. cbn [map] in E. rewrite app_comm_cons,rev_unit in E.
 pose proof (f_equal (hd 0%N) E) as Ey. apply (f_equal (@tl N)) in E. cbn [hd tl] in Ey,E. subst Y.
 pose proof (token_floor P x g Reg ltac:(lia) ltac:(lia)) as Tk. pose proof (four_pos (Pnx P)).
 replace (returnGap P x g+2)%N with (Z.to_N (token P x g)) in Next by (unfold returnGap;lia).
 assert (Lab:forall v,N.of_nat (v+2)::Bs=rev (X::map (fun h=>(h+2)%N) (gapsOf P (map b (seq 0 m))++[N.of_nat v]))).
 { intro v. rewrite map_app. cbn [map]. rewrite app_comm_cons,rev_unit,E. f_equal. lia. }
 exists c',(ls l (btoks Bs)). split;[exact Run|]. split.
 - refine (child_stops P x g gf _ _ _ Reg ltac:(lia) (conj _ Hi) (conj _ Half) Next);[clear - Lo|clear - V];lia.
 - intros v R'. pose proof (labels_ready _ _ _ _ l R' (brings_two C) (Lab v)) as Ret. rewrite row_tape.
   replace (N.of_nat (v+2)-2)%N with (N.of_nat v) in Ret by lia. rewrite Nat2N.id,trailR_app in Ret. exact Ret.
Qed.
Local Transparent merge_fee.thirdGap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition paid4 p:=Z.to_nat (p4 p).
Lemma paid4_eq p : Z.of_nat (paid4 p)=p4 p.
Proof. unfold paid4. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
