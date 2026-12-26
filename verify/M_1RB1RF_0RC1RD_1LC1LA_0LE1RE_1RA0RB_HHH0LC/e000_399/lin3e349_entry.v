From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e221_start lin3e251_size lin3e254_loop lin3e257_budget lin3e259_block lin3e263_age lin3e268_profile lin3e283_live lin3e284_shelf lin3e287_level lin3e288_higher lin3e289_level lin3e294_result lin3e295_lift lin3e296_five lin3e305_after lin3e306_link lin3e307_lag lin3e312_dates lin3e319_cut lin3e328_opening lin3e336_front lin3e341_stored lin3e344_word lin3e346_real lin3e346_reset lin3e349_answer lin3e349_prepare lin3e349_suffix lin3e38_lvl lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e221_loop lin3e221_start lin3e259_block lin3e283_live lin3e263_age lin3e137_cnt lin3e312_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e288_higher lin3e296_five lin3e254_loop lin3e251_size lin3e306_link lin3e305_after lin3e307_lag.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e319_cut lin3e38_lvl lin3e328_opening lin3e221_start lin3e341_stored lin3e346_reset lin3e346_real lin3e349_prepare lin3e294_result lin3e349_answer lin3e336_front lin3e344_word lin3e295_lift lin3e349_suffix lin3e296_five.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e298_table.terminal_input lin3e297_offer.new_offer lin3e300_group.new_top currentR cntA DatedInv output lin3e288_group.loaded.
Lemma show_level : level 1=5. Proof. reflexivity. Qed.
Lemma show_high : table_at 5 3 12 13 3 14 15 0 (S 1)=high5. Proof. reflexivity. Qed.
Lemma answer_eq (f:ldat->Z->lin3e257_budget.fields->nat->bool*N) v g :
 let ka:=level 1 in let D:=table_at ka 3 12 13 3 14 15 0 in
 let mode:=established 8 1 1 in let r:=currentR ka 8 64 in
 let z:=output ka 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15 in
 f (D (S 1)) (summit (S 1) D mode 64 r 15) z scale256 =
 f high5 feed64 (output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15) scale256.
Proof. cbv zeta. rewrite show_level,show_high. unfold feed64. reflexivity. Qed.
Local Opaque lin3e294_result.finish summit.
Theorem good_entry Rt r v g xs a c :
 c0 -[L3]->+ c -> Horizon Rt r v g xs a c -> (Z.of_nat g mod 4=0)%Z ->
 exists Rt top c,
 c0 -[L3]->+ c /\ DatedInv 1 count5 bottom5 Rt stack5 8 stamp5 144 top c /\
 Reserve (PL 5 3) top /\ rest_classes last_one Rt.
Proof.
 set (ds:=stack5).
 intros Run H M.
 destruct (prepare _ _ _ _ _ _ _ H) as [Eq E].
 destruct H as (_ & _ & Bound & Stack).
 destruct (response v g (proj1 Stack) Bound Eq M) as [Parity W].
 destruct (fits_seven 7 (le_n _)) as [K I0].
 assert (Look:long_enough 8 1 1 1 100) by (change (3260<=3503);exact (Nat.le_add_r 3260 243)).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 pose proof (train_horizon 7 1 1 1 true bottom5 Rt 3 12 13 3 14 15 0 8 1 64
   (brief (full4 5 v g)) c 100 15 scale256 K I0 E (le_n 1) Look Reg Gates) as Tr.
 cbv zeta in Tr. rewrite (answer_eq lin3e294_result.finish v g) in Tr.
 destruct Tr as (Gap & _ & Budget & _ & _ & R & mid & h & Word & P & First & Load & Len & Tests & _ & _ & _ & _ &
       dst & Path & Both & End).
 assert (D:TowD ds).
 { exact (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) Budget). }
 pose proof (set_lag 1 (cntA 2 true) bottom5 _ 3 (d3K 5 12 13 3) (higher 5 14 15 0)
    1 8 1 144 _ dst 1 2 D End) as Last.
 pose proof (proj2 (proj2 (Tests 1 (le_n 1))) Len) as Size.
 pose proof (charge_step R _ mid First Size) as Reserve0.
 do 3 eexists. split;[exact (progress_trans _ _ _ _ Run Both)|].
 split;[exact Last|]. split;[exact Reserve0|].
 pose proof (response_fields v g
    (output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15) W) as PW.
 unfold result64 in PW,Parity.
 pose proof (offer_step R _ mid First Size Load PW) as Price.
 exact (solve_suffix _ _ _ Gap Word Parity Price).
Qed.
