(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e136_to_e608_balance e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow
 e494_to_h10_route e495_to_e498_short e516_to_e581_gate e53_to_e231_rear.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e545_layout.
Import lin3e34_tr lin3e8_arith lin3e11_inv.
Local Open Scope nat_scope.
Lemma more P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. rewrite trR_length,map_length. reflexivity. Qed.
End lin3e545_layout.

Module lin3e552_max.
Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate lin3e34_tr lin3e39_inst lin3e545_layout.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma last_bounded f rs r :
 budgeted f r rs -> last (newL (dP f) r rs) 0<=dM f.
Proof.
 intros (_ & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP f) r rs<>[]).
 { intro H. pose proof (more (dP f) r rs). rewrite H in H0. discriminate. }
 apply (fun X=>proj2 (proj1 (B (last (newL (dP f) r rs) 0) X))).
 pose proof (app_removelast_last 0 F) as Y.
 rewrite Y at 2. apply in_or_app. right. left. reflexivity.
Qed.
End lin3e552_max.

Module lin3e569_track.
Import lin3e530_ledger lin3e11_inv lin3e34_tr lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* At visit h exactly floor(h/2) markers have been written. The parity
   of h tells us whether the first slot is already occupied. *)
Definition spare (a:option N) := match a with None=>1 | Some _=>0 end.
Definition onLedger P l c r h z :=
 let rs:=ledger l c r h (h/2) in
 solid P rs /\ exists G a b t, z=lvOf P (rs,G,a,b)::t /\ 2*(h/2)+spare a=h.
Lemma drop_solid P r rs :
 solid P (newL P r rs) -> solid P (removelast (newL P r rs)).
Proof.
 generalize (newL P r rs). intros [|a t] H;[constructor|].
 unfold solid in *. assert (J:a::t<>[]) by discriminate. rewrite (app_removelast_last 0%Z J) in H.
 apply Forall_app in H. exact (proj1 H).
Qed.
End lin3e569_track.

Module lin3e540_entry.
Import lin3e203_ret lin3e213_train lin3e371_end lin3e532_budget lin3e366_join lin3e371_drain lin3e35_kap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4.
Definition firstHeight ka := throughD ka (depthD ka).
Lemma first_credit ka i h :
 (3*p4 i-power (next_size (P0K ka))-power (depthD ka)-power (firstHeight ka)<=Z.of_nat h)%Z ->
 creditAt i (firstHeight ka) h.
Proof.
 intro A. pose proof (depth_formula ka).
 assert (B:depthD ka<firstHeight ka) by (unfold firstHeight,throughD,endHeight;lia).
 pose proof (growth (next_size (P0K ka)) (firstHeight ka) ltac:(lia)).
 pose proof (growth _ _ B). unfold creditAt. pose proof (four_pos (firstHeight ka+3)). unfold power in *. rewrite <-!p4_eq in *. lia.
Qed.
End lin3e540_entry.

Module lin3e551_gap.
Local Open Scope nat_scope.
Definition launch u := 4*S (S u).
End lin3e551_gap.

Module lin3h52_root.
Import lin3e223_place lin3e20_zone lin3e525_tick lin3h15_base lin3h15_e505_step lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
(* At date 2D+3 the last slot calls the next row for amtD. A
   return, including a short exit, restores just the refund. *)
Definition amtD ka D : Z :=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Definition rowD ka D (z:list lev) : list lev := line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Definition restart ka D (z:list lev) := line ka (2*(D+2)) (startRow (D+2) (refund ka D)) z.
End Line.
End lin3h52_root.

Module lin3e578_head.
Import lin3e41_tow lin3e27_geo lin3e39_inst lin3e549_weight lin3e255_tick lin3e257_measured lin3e223_place
 lin3e549_bounds lin3e505_step lin3e512_turn.
Local Open Scope nat_scope.
Lemma as_upper k r :
 upMass (lowD k 3) r=vL lam3 (kap3K k) r.
Proof.
 rewrite lam3_eq,kap3K_eq. unfold upMass.
 refine (f_equal2 (fun l c=>vL l c r) _ _).
 - apply f_equal. reflexivity.
 - cbv beta iota zeta delta [lowD root dlam dkap dP]. reflexivity.
Qed.
End lin3e578_head.
