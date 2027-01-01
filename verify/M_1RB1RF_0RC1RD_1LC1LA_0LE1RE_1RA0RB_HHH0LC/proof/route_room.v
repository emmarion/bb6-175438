(* The size of the register that comes back to the contact row lies between fixed multiples of the contact row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height level_number pair_first pair_three root_date_index root_last_turn route_form row_turns token_formula size_costs size_level trail_end.
From L3 Require Import cut_table row_visit stop_opening token_balance.
Import level_number pair_first pair_place row_visit size_level pair_three root_date_index route_form stop_opening row_turns.
Local Open Scope nat_scope.
(* A date of the root costs four turns, and it lengthens the register by
   P+3 cells, which is four turns less one cell. So the turns left at the
   end and four per date make one number, whatever the last turn is: it is
   at most 16 F for F=4^(k-2). Without the dates before C it is more than 2 F;
   at level 4 this is exact. There C=50; when 4 divides C, one date more is free. *)
Lemma visits o n : let k:=level n in let F:=4^(2+n) in let C:=rootDateO o k in let q:=lastTurnO o k in
 let u:=trail_end.turnsLeftO o (S n) (root_date_index.pairsO o q) in
 u+4*S q<=16*F /\ F+4<=u /\ 2*F+1<=u+4*(S q-C) /\ (C mod 4=0 -> 2*F+5<=u+4*(S q-C)).
Proof.
 intros k F C q u. assert (K:k=n+4) by (unfold k,level;lia).
 assert (Shift:cntA (S n) o<=cntA (S n) false<=cntA (S n) o+1)
   by (unfold cntA;destruct o;lia).
 pose proof (root_last_turn.turn_limit o n q (root_last_turn.turn_room o k ltac:(lia))) as Room.
 unfold root_date_index.pairsO in Room.
 assert (H:root_date_index.pairsO o q=14-2*pair_three.origin o+4*q /\ pair_three.origin o<=1) by (split;[reflexivity|destruct o;cbn;lia]).
 pose proof (proj2 (trail_end.turns_specO o (S n) (root_date_index.pairsO o q) ltac:(lia))) as V. fold u in V.
 assert (1<=trail_end.leftCountO o (S n)<=2)
   by (unfold trail_end.leftCountO;destruct (Nat.even _);lia).
 pose proof (contact_height.cnt_closed (S n)) as M.
 replace (S n+2) with (S (2+n)) in M by lia. rewrite Nat.pow_succ_r' in M. fold F in M.
 destruct (contact_height.row_prices k (2+n) ltac:(lia) ltac:(lia)) as (D & _ & _ & _ & _ & _ & _ & I). fold F in D,I.
 destruct (cut_root.root_dates o k ltac:(lia)) as (RE & _). fold C q in RE.
 destruct (root_last_turn.root_date o k ltac:(lia)) as (_ & _ & RH & RL). destruct (root_last_turn.turn_date o k ltac:(lia)) as (_ & _ & TH & _).
 unfold size_level.pK in RH,RL,TH. fold C in RH,RL. fold q in TH.
 destruct (root_turn.seed_bits o) as (B0 & B1).
 assert (F16:16<=F) by exact (Nat.pow_le_mono_r 4 2 (2+n) ltac:(lia) ltac:(lia)).
 assert (F0:n=0->F=16) by (intros ->;reflexivity). assert (F1:n=1->F=64) by (intros ->;reflexivity).
 pose proof (Nat.div_mod_eq C 4) as C4. clearbody F C q u. assert (Two:n=0 \/ n=1 \/ 2<=n) by (clear;lia). destruct Two as [N|[N|Two]].
 - specialize (F0 N). assert (C=50) by (clear - RH RL B0 B1 D F0 N K;lia). clear RL RH I F1. subst n F C. destruct o;cbn [pair_three.origin] in H;repeat split;lia.
 - specialize (F1 N). assert (C<=209) by (clear - RH D B1 F1 N K;lia). clear RH I F0. subst n F. repeat split;lia.
 - clear F0 F1. repeat split;lia.
Qed.
(* A register of u turns of X=PK+3 cells, up to its tag and the front,
   then lies above the contact size T, and g dates of the root bring it
   above 2*T. Even with P+4 cells for each of its z dates it stays below 21*T. *)
Lemma cost F X T P g z u w :
 16<=F -> 100*F<=X -> P+4=4*X -> F*(X-3)<=T -> T+3<=F*X ->
 F+4<=u -> 2*F+1<=u+4*g -> u+4*z<=16*F ->
 u*X+X+g<=w<=u*X+8*F+16*X+60 ->
 T+P+7<=w /\ 4*T+P+16<=2*(w+g*(P+3)) /\ w+z*(P+4)<=21*T.
Proof.
 intros F16 XF PX LT HT U L H W.
 pose proof (Nat.mul_le_mono_r _ _ X U).
 pose proof (Nat.mul_le_mono_r _ _ X L).
 pose proof (Nat.mul_le_mono_r _ _ X H).
 pose proof (Nat.mul_le_mono_r 16 F X F16).
 assert (E:g*(P+3)+g=4*(g*X)) by (clear - PX;nia).
 assert (Z:z*(P+4)=4*(z*X)) by (rewrite PX;ring).
 rewrite Nat.mul_sub_distr_l in LT.
 rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc in *.
 repeat split;lia.
Qed.
Local Opaque row_turns.rootDateO row_turns.lastTurnO P0K upperP.
(* The register behind the root and the rows above it. *)
(* The register that a route brings to the root: its width w leaves room for the reader, the turns of the root since its stop C bring it to the
   height of the contact, and P+4 cells for every date of the root would still fit. Neither the origin nor the route matters otherwise. *)
Theorem route_room {c} o n (RT:Route c o (S n)) :
 let k:=level n in let P:=upperP k in let T:=size_costs.PL k (2+n) in
 let q:=row_turns.lastTurnO o k in let C:=cut_table.stopAt o k q 0 in
 let w:=widthAt RT q in
 T+P+7<=w /\ stop_opening.baseH k T<=w+(S q-C)*(P+3)+C/2+(if C mod 4=?1 then 0 else P+3) /\ w+S q*(P+4)<=21*T.
Proof.
 intros k P T q C w. assert (K:k=n+4) by (unfold k,level;lia).
 pose proof (proj1 (cut_root.root_dates o k ltac:(lia))) as Late0. destruct (cut_table.root_stop o k q ltac:(lia) Late0) as (A0 & A1).
 assert (Late:C<=q) by exact (proj1 (cut_table.stop_spec o k q 0)). fold C in A0,A1.
 destruct (visits o n) as (Q4 & V & N0 & N4). fold k q in Q4,V,N0,N4. set (A:=row_turns.rootDateO o k) in *.
 set (u:=trail_end.turnsLeftO o (S n) (pairsO o q)) in *.
 (* The turns of the root, with the one that its slot holds at C. *)
 assert (G:exists g,S q-C<=g<=S q-A /\ g*(P+3)<=(S q-C)*(P+3)+(if C mod 4=?1 then 0 else P+3) /\ 2*4^(2+n)+1<=u+4*g).
 { clear - N0 N4 A0 A1 Late. destruct (Nat.eq_dec C A) as [E|E];[exists (S q-C);rewrite E;split;[lia|split;[lia|lia]]|]. replace C with (S A) in * by lia.
   pose proof (Nat.div_mod_eq A 4). pose proof (Nat.div_mod_eq (S A) 4). pose proof (Nat.mod_upper_bound (S A) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound A 4 ltac:(lia)).
   destruct (Nat.eqb_spec (S A mod 4) 1) as [M|M];[specialize (N4 ltac:(lia));exists (S q-S A)|exists (S q-A);replace (S q-A) with (S (S q-S A)) by lia];(split;[lia|split;[lia|lia]]). }
 destruct G as (g & G & Turns & N).
 pose proof (Nat.le_trans _ _ _ (root_last_turn.origin_age o k ltac:(lia)) A0 : 50<=C) as C50.
 assert (Start:origin o<=1) by (destruct o;cbn;lia).
 assert (W:u*(PK k+3)+(PK k+3)+g<=w<=u*(PK k+3)+8*4^(2+n)+16*(PK k+3)+60).
 { pose proof (rt_size RT) as Size. pose proof (proj1 (rt_band RT)) as Wide. pose proof (seed_small o (S n)) as Tag. change (S (S n)+2) with k in Size,Wide.
   unfold w,widthAt,exitW,countO. change (S (S n)+2) with k. fold u. clear - Size Wide Tag Start Q4 C50 Late G A1. lia. }
 destruct (contact_height.row_prices k (2+n) ltac:(lia) ltac:(lia)) as (D & _ & _ & LT & HT & _ & _ & Deep). fold T in LT,HT.
 assert (F16:16<=4^(2+n)) by exact (Nat.pow_le_mono_r 4 2 (2+n) ltac:(lia) ltac:(lia)).
 destruct (cost (4^(2+n)) (PK k+3) T P g (S q) u w F16 ltac:(unfold PK;lia) ltac:(change P with (Pnx (PK k));unfold Pnx;lia)
   ltac:(rewrite Nat.add_sub;exact LT) HT V N Q4 W) as (Low & Gain & Top).
 assert (PQ:P=8*P0K k+16) by (change P with (Pnx (PK k));unfold Pnx,PK;lia). unfold stop_opening.baseH.
 set (step:=g*(P+3)) in *. set (more:=(S q-C)*(P+3)) in *. set (slot:=if C mod 4=?1 then 0 else P+3) in *. clearbody more slot. clearbody w step T. clear - Low Gain Top PQ Turns. lia.
Qed.
